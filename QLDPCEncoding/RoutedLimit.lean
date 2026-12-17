import QLDPCEncoding.KeyScale
import QLDPCEncoding.RoutingScale
import QLDPCEncoding.RoutedOutput

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT
attribute [local instance] AddressLevel.eqX

theorem assemble_card {A I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (R : Recipe A) (ok : R.Sound) {s : ℕ} (o : Fin s ≃ I) (t : ℕ) (ht : 256 ≤ t) :
    R.assemble (cardOrder o) t ht ok = R.assemble o t ht ok := by
  have h : s = Fintype.card I := (Fintype.card_fin s).symm.trans (Fintype.card_congr o)
  subst s
  rfl

private theorem schedule_total {c n q g l x : ℕ} (hn : 0 < q) (hq : q ≤ n)
    (hg : x+g ≤ c*q*(1+Nat.log 2 q)) (hl : 1+l ≤ c*(1+Nat.log 2 q)) :
    g+l ≤ n*((2*c)*(1+Nat.log 2 n)^1) := by
  have hm : Nat.log 2 q ≤ Nat.log 2 n := Nat.log_monotone hq
  have h₁ : g ≤ c*n*(1+Nat.log 2 n) := by
    apply ((Nat.le_add_left _ _).trans hg).trans
    gcongr
  have h₂ : l ≤ c*n*(1+Nat.log 2 n) := by
    apply ((Nat.le_add_left _ _).trans hl).trans
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (hn.trans_le hq)) (Nat.add_le_add_left hm _)
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)

/-- Choose the width before generating the schedule. Only c depends on
the fixed local code and tower height. -/
def scheduleWidth (c n q : ℕ) :=
  routingWidth q (n*(c*(1+Nat.log 2 n)^1)+n)

set_option maxHeartbeats 600000 in
theorem routedOutput_limit [Nonempty A] (hh : 0 < R.height)
    (U : Module.Basis (Fin b) Bit H.mulVecLin.ker) (V : Module.Basis (Fin f) Bit J.mulVecLin.ker) :
    ∃ C d : ℕ, ∀ (t : ℕ) (ht : 256 ≤ t),
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    R.Bounded t B.level → r ≤ t →
    letI := B.issued.finite
    letI := B.level.ops.group B.issued.legal
    ∀ (W : PairedLabels A B.level.X) (hw : W.inverse = flip) (hp : IsPGroup 2 B.level.X),
    Bundle.Scheduled (D.atGroup W hw hp) (E.atGroup W.reverseTranslations hw hp)
      U V (R.height-1) (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k) →
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    let w := scheduleWidth (2*encoderConstant r a (R.height-1)) n B.level.n
    ∃ y z, R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
      R.routedOutput ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) w t = some z ∧
      z.value = y.value ∧ z.work ≤ C*n*(1+Nat.log 2 n)^d ∧
      ∃ a, R.keyOutput ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) w t = some a ∧
        a.value = y.value ∧ a.work ≤ C*n*(1+Nat.log 2 n)^d := by
  let a := Fintype.card A
  let c := encoderConstant r a (R.height-1)
  let S := streamConstant r b f a (R.height-1)
  obtain ⟨K,e,hs⟩ := routing_scale R.height r a (2*c) 1
  obtain ⟨T,j,hkey⟩ := R.priced_key_scale hh (2*c) 1
  obtain ⟨L,i,hL⟩ := R.coefficientLimit (r*r*(a+1)) hh
  refine ⟨K+S+T+2*(R.height+1)*(204*L),max (max (max e 2) j) (i+91),?_⟩
  intro t ht B hb hrt
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro W hw hp hsch a' n w
  have ha : 0 < a := Fintype.card_pos
  obtain ⟨y,hy,hyb⟩ := R.serialization_bound ok labels D E p q m k t ht U V ha W hw hp hsch
  obtain ⟨ls,x,z,hls,hx,hz,_,_,_,_,hg,hd⟩ := hsch
  have hlen := (hadamards_spec B.level labels D E W hw hp).2.2
  rw [← hlen] at hg
  have he : Fintype.card B.level.X = B.level.n :=
    (Fintype.card_congr B.level.order.symm).trans (Fintype.card_fin _)
  have hn : 0 < B.level.n := he ▸ Fintype.card_pos (α := B.level.X)
  rw [Fintype.card_fin,he] at hx hz hg
  rw [Fintype.card_fin] at hd
  obtain ⟨bg,bd⟩ := pivotTotals _ _ _ _ _ _ x z hx hz hg hd
  have hq : B.level.n ≤ n := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ ha)
  have hlen' := schedule_total hn hq bg bd
  have hm := R.routing_with_width ok (cardOrder (Equiv.refl (Fin r))) labels D E p q m k t ht hh
  rw [assemble_card] at hm
  obtain ⟨_,_,out,_,_,_,hout,_,hcost⟩ := hm ls hls _ ((Nat.le_add_right _ _).trans hlen')
  rw [Fintype.card_fin] at hcost
  have hfinal := hcost.trans (hs n B.level.n _ _ (hn.trans_le hq) hq hlen')
  obtain ⟨z',u,hz',hu,heq,hwork⟩ := R.routedOutput_spec ok labels D E p q m k
    (fun i => (U i).val) (fun i => (V i).val) w t ht ha hy
  have hout' : z' = out := Option.some.inj (hz'.symm.trans hout)
  have hbase : u.work ≤ (K+S)*n*(1+Nat.log 2 n)^(max e 2) := by
    rw [hwork,hout',add_mul,add_mul]
    apply Nat.add_le_add
    · exact hfinal.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    · exact hyb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have hspec := R.keyOutput_spec ok labels D E p q m k
    (fun i => (U i).val) (fun i => (V i).val) hh w t ht hrt
  dsimp only at hspec
  rw [assemble_card] at hspec
  have hu' := hu
  unfold routedOutput at hu'
  rw [dif_pos ht] at hu'
  obtain ⟨a₁,ha₁,va₁,wa₁⟩ := hspec ls u hls hu'
  have hsum : u.work+2*(((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n ls.flatten.length ls.length) ≤
      (K+S+T)*n*(1+Nat.log 2 n)^(max (max e 2) j) := by
    conv_rhs => rw [add_mul,add_mul]
    apply Nat.add_le_add
    · exact hbase.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    · exact (hkey t B.level B.numbered hb n _ _ hn hq hlen').trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  obtain ⟨Z,hZ,_,hwork'⟩ := hL t B.level hb
  have hc : B.columnWork (Fintype.card (Fin r)) (Fintype.card A) ≤
      (R.height+1)*((204*L)*n*(1+Nat.log 2 n)^(i+91)) := by
    unfold Bundle.columnWork
    rw [Fintype.card_fin,issuedMeter_bound B.numbered hZ]
    apply Nat.mul_le_mul_left
    apply (stepCharge_le _ _ _).trans
    rw [pow_add,← mul_assoc, mul_assoc 204 L n,mul_assoc 204 (L*n)]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.log_monotone hq) _) _)
    apply Nat.mul_le_mul_left
    have h₀ := hwork' _ le_rfl _ le_rfl
    apply ((Nat.le_add_left _ _).trans h₀).trans
    have hl : Nat.log 2 B.level.n ≤ Nat.log 2 n := Nat.log_monotone hq
    gcongr
  have ht' : u.work+2*(((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n ls.flatten.length ls.length+
      B.columnWork (Fintype.card (Fin r)) (Fintype.card A)) ≤
      (K+S+T+2*(R.height+1)*(204*L))*n*(1+Nat.log 2 n)^(max (max (max e 2) j) (i+91)) := by
    rw [Nat.mul_add 2,← add_assoc]
    conv_rhs => rw [add_mul,add_mul]
    apply Nat.add_le_add
    · exact hsum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    · apply (Nat.mul_le_mul_left 2 hc).trans
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      exact le_of_eq (by ring)
  exact ⟨y,u,hy,hu,heq,(Nat.le_add_right _ _).trans ht',a₁,ha₁,va₁.trans heq,wa₁.trans ht'⟩

end QLDPCEncoding.AddressLevel.Recipe
