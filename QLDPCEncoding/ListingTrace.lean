import QLDPCEncoding.PivotTrace
import QLDPCEncoding.JoinedListing

namespace QLDPCEncoding.AddressLevel.Recipe
open AdditiveFFT FastLine
attribute [local instance] AddressLevel.eqX

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)


def ListingTrace (t : ℕ) (ht : 256 ≤ t) (work : ℕ) :=
  let o := cardOrder (Equiv.refl (Fin r))
  let B := R.assemble (Equiv.refl (Fin r)) t ht ok
  let a := Fintype.card A
  let n := a*(a*B.level.n)
  let w := scheduleWidth (2*encoderConstant r a (R.height-1)) n B.level.n
  ∃ x z, R.pivotEndpoints ok o labels t ht D E = some (x,z) ∧
    NumericRows.SolveTrace w R.height (r*B.level.n) x ∧
    NumericRows.SolveTrace w R.height (r*B.level.n) z ∧ x.work+z.work ≤ work

set_option maxHeartbeats 900000 in
theorem listing_trace [Nonempty A] (hh : 0 < R.height)
    (U : Module.Basis (Fin b) Bit H.mulVecLin.ker) (V : Module.Basis (Fin f) Bit J.mulVecLin.ker) :
    ∀ (t : ℕ) (ht : 256 ≤ t),
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    r ≤ t →
    letI := B.issued.finite
    letI := B.level.ops.group B.issued.legal
    ∀ (W : PairedLabels A B.level.X) (hw : W.inverse = flip) (hp : IsPGroup 2 B.level.X),
    Bundle.Scheduled (D.atGroup W hw hp) (E.atGroup W.reverseTranslations hw hp)
      U V (R.height-1) (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k) →
    let a := Fintype.card A
    let n := a*(a*B.level.n)

    ∀ out, R.joinedListing ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val)
        (2*encoderConstant r a (R.height-1)) t = some out →
    R.ListingTrace ok labels D E t ht out.work := by
  intro t ht B hrt
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro W hw hp hsch a n out ho
  obtain ⟨ls,x,z,hls,hx,hz,_,_,_,_,hg,hd⟩ := hsch
  have he : Fintype.card B.level.X = B.level.n :=
    (Fintype.card_congr B.level.order.symm).trans (Fintype.card_fin _)
  rw [Fintype.card_fin,he] at hx hz hg
  rw [Fintype.card_fin] at hd
  have bg := (pivotTotals _ _ _ _ _ _ x z hx hz hg hd).1
  let c := encoderConstant r a (R.height-1)
  have ha : 0 < a := Fintype.card_pos
  have hq : B.level.n ≤ n := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ ha)
  have hcap : ls.flatten.length ≤ n*((2*c)*(1+Nat.log 2 n)^1) := by
    apply ((Nat.le_add_left _ _).trans bg).trans
    rw [pow_one,← mul_assoc,mul_comm n]
    exact Nat.mul_le_mul (Nat.mul_le_mul (show c ≤ 2*c by omega) hq)
      (Nat.add_le_add_left (Nat.log_monotone hq) _)
  have hm := R.pivot_trace ok (cardOrder (Equiv.refl (Fin r))) labels D E p q m k t ht hh
    (by simpa using hrt)
  rw [assemble_card] at hm
  obtain ⟨u,v,hu,tu,tv⟩ := hm ls hls _ hcap
  rw [Fintype.card_fin] at tu tv
  refine ⟨u,v,hu,tu,tv,?_⟩
  unfold joinedListing at ho
  rw [dif_pos ht] at ho
  obtain ⟨checks,_,ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨gates,hg',ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  unfold keyEncoder at hg'
  dsimp only at hg'
  rw [hu] at hg'
  obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp hg'
  simp only [BitListing.joinStreams]
  omega

end QLDPCEncoding.AddressLevel.Recipe
