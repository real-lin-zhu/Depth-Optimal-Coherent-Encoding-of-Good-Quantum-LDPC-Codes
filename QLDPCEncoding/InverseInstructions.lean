import QLDPCEncoding.ExtensionEstimate
import QLDPCEncoding.AddressRecipe
import QLDPCEncoding.DyadicGap

namespace QLDPCEncoding.AddressLevel
open AddressOps.Edge FastLine
attribute [local instance] eqX

variable {I A C : Type} [Fintype I] [DecidableEq I] {r a c : ℕ}

/-- Instructions on the same address type as the check generator.
The seed supplies a period and every positive height returns layers. -/
structure Instructions (I : Type) [Fintype I] [DecidableEq I] (B : AddressLevel A) (t level : ℕ) where
  finite : Fintype B.X
  legal : B.ops.Lawful
  wide : 2^256 ≤ B.n
  floor : t ≤ B.n
  call : Call I B.X
  certified :
    letI := finite
    letI := B.ops.group legal
    ∃ cost, call.Valid cost ∧ (Fintype.card I ≤ t → ∀ d, call.Sized d level cost)

namespace Instructions

def start (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) (ht : 256 ≤ t)
    (B : AddressLevel A) (hs : ∃ e : B.X ≃ FreeSeed.seed (t+2), B.ops.Models e) :
    Instructions I B t 0 where
  finite := Fintype.ofEquiv _ B.order
  legal := by
    obtain ⟨e,h⟩ := hs
    exact ⟨_,inferInstance,e,h⟩
  wide := by
    obtain ⟨e,_⟩ := hs
    have h : Fintype.card (FreeSeed.seed (t+2)) = B.n :=
      (Fintype.card_congr (B.order.trans e).symm).trans (Fintype.card_fin _)
    have hw := FreeSeed.size (t+2) (by omega)
    rw [h] at hw
    have ht' : 256 ≤ Nat.log 2 B.n := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ t+2 by omega)
      omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ht').trans
      (Nat.pow_log_le_self _ (Nat.zero_lt_of_lt (B.order.symm B.ops.unit).isLt).ne')
  floor := by
    obtain ⟨e,_⟩ := hs
    have h : Fintype.card (FreeSeed.seed (t+2)) = B.n :=
      (Fintype.card_congr (B.order.trans e).symm).trans (Fintype.card_fin _)
    have hw := FreeSeed.size (t+2) (by omega)
    rw [h] at hw
    have hp : t+2 < 2^(t+2) := Nat.lt_two_pow_self
    have := Nat.log_le_self 2 B.n
    omega
  call := .seed (2*((t+2-1)*Nat.log 2 B.n+1))
  certified := by
    refine ⟨fun _ => ⟨0,0,0⟩,?_⟩
    obtain ⟨e,h⟩ := hs
    have hc : B.n = Fintype.card (FreeSeed.seed (t+2)) :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr (B.order.trans e))
    have hp := freePeriods (t+2)
    rw [← hc] at hp
    let _ := Fintype.ofEquiv _ B.order
    let _ := B.ops.group ⟨_,inferInstance,e,h⟩
    refine ⟨SeedPeriods.transfer (B.ops.decode e h) hp,fun _ d => ?_⟩
    refine ⟨rfl,by positivity,?_⟩
    intro m hm
    have hsize : Fintype.card (FreeSeed.seed (t+2)) ≤ 2*m := by
      have hz := Fintype.card_congr B.order.symm
      rw [Fintype.card_fin] at hz
      omega
    rw [hc]
    exact FastLine.seedBound (t+2) m _ (by omega) rfl hsize

variable {t level : ℕ}

def pair {B : AddressLevel A} (v : Instructions I B t level) (k m : ℕ) :
    Instructions I (B.paired k m) t level :=
  ⟨v.finite,v.legal,v.wide,v.floor,v.call,v.certified⟩

variable {B : AddressLevel A} (v : Instructions I B t level)
  (u : Fin a ≃ A) (w : Fin c ≃ C) (P : Matrix C A Bit) (ha : 2*c+1 ≤ a)

include v in
theorem extendLaw : (B.extend u w P).ops.Lawful := by
  classical
  let _ := v.finite
  let _ := B.ops.group v.legal
  let _ : Fintype A := Fintype.ofEquiv _ u
  have h : B.Represents B.label := ⟨Equiv.refl _,B.ops.self _,fun _ => rfl⟩
  obtain ⟨e,he,_⟩ := B.extend_spec h u w P
  exact ⟨_,inferInstance,e,he⟩

include ha in
def extend [Nonempty I] (rows : Fin r ≃ I) : Instructions I (B.extend u w P) t (level+1) := by
  let _ := v.finite
  let T := basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P
  let L := Nat.clog 2 (T.size+2)
  let k := gapIndex L
  have hm : 2^256 ≤ T.size := v.wide.trans (basis_lower B u w P ha)
  have hs := gapIndex_spec T.size L hm rfl
  have hz : 2^(k+1) < T.size :=
    (Nat.le_mul_of_pos_left _ (by have := hs.1; positivity : 0 < 16*L^2)).trans_lt hs.2.2.2
  let b := v.extendLaw u w P
  let F : Fintype (Binary T.size × B.X) := inferInstance
  refine ⟨F,b,
    v.wide.trans ((Nat.lt_two_pow_self).le.trans (extend_lower B u w P ha)),
    v.floor.trans ((Nat.lt_two_pow_self).le.trans (extend_lower B u w P ha)),
    .recurse (AddressOps.Edge.compile B.ops (B.edgeIndices u) T v.legal b rows B.order k hz v.call),?_⟩
  obtain ⟨cost,hc,hsz⟩ := v.certified
  refine ⟨budget T rows k v.call cost,
    compile_correct B.ops (B.edgeIndices u) T v.legal b rows B.order k hz v.call hs.2.1 cost hc,?_⟩
  intro hr d
  have hj : Fintype.card B.X = B.n :=
    (Fintype.card_congr B.order.symm).trans (Fintype.card_fin _)
  let _ : Nonempty B.X := ⟨B.ops.unit⟩
  have hx : B.n ≤ T.size := basis_lower B u w P ha
  exact ⟨level,rfl,estimate T rows v.call cost (hsz hr d) hm (hj.le.trans hx)
    (hr.trans (v.floor.trans hx))⟩

end Instructions
end QLDPCEncoding.AddressLevel
