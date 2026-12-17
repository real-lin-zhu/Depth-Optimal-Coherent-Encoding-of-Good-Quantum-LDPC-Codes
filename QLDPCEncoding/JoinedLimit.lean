import QLDPCEncoding.RecordPrice
import QLDPCEncoding.ListingTrace

namespace QLDPCEncoding.AddressLevel.Recipe
open AdditiveFFT
attribute [local instance] AddressLevel.eqX

private theorem sumCharges {D e h C d n x y z : ℕ}
    (hx : x ≤ D*n*(1+Nat.log 2 n)^e) (hz : z ≤ C*n*(1+Nat.log 2 n)^d)
    (hy : y ≤ x+h*n*(1+Nat.log 2 n)^2+z) :
    y ≤ (D+h+C)*n*(1+Nat.log 2 n)^(max e (max 2 d)) := by
  refine hy.trans ?_
  rw [add_mul,add_mul,add_mul,add_mul]
  have hn : 0 < 1+Nat.log 2 n := by omega
  exact Nat.add_le_add (Nat.add_le_add
    (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))
    (hz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)

set_option maxHeartbeats 600000 in
theorem joinedListing_limit [Nonempty A] (hh : 0 < R.height)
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
    ∃ y z, R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
      R.joinedListing ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val)
        (2*encoderConstant r a (R.height-1)) t = some z ∧
      z.value = y.value ∧ z.work ≤ C*n*(1+Nat.log 2 n)^d := by
  let u := fun i => (U i).val
  let v := fun i => (V i).val
  obtain ⟨C,d,hk⟩ := R.routedOutput_limit ok labels D E p q m k hh U V
  obtain ⟨K,e,hc⟩ := R.digitStreams_limit labels flip H J u v Fintype.card_pos hh
  refine ⟨K+siteConstant R.height r+C,max e (max 2 d),?_⟩
  intro t ht B hb hrt
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro W hw hp hsch a n
  obtain ⟨x,hx,hv,hb'⟩ := hc t B.level hb B.numbered
  obtain ⟨y,_,hy,_,_,_,z,hz,he,hcost⟩ := hk t ht hb hrt W hw hp hsch
  obtain ⟨out,ho,hov,how⟩ := R.joinedListing_spec ok labels D E p q m k u v
    (2*encoderConstant r a (R.height-1)) t ht x z hx hv hz
  exact ⟨y,out,hy,ho,hov.trans he,sumCharges hb' hcost how⟩

set_option maxHeartbeats 600000 in
theorem pricedListing_limit [Nonempty A] (hh : 0 < R.height)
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
    ∃ y z, R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
      R.joinedListing ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val)
        (2*encoderConstant r a (R.height-1)) t = some z ∧
      z.value = y.value ∧ R.ListingTrace ok labels D E t ht z.work ∧
      z.work * FastLine.NumericRows.recordPrice
        (scheduleWidth (2*encoderConstant r a (R.height-1)) n B.level.n) ≤
        C*n*(1+Nat.log 2 n)^d := by

  obtain ⟨c,i,hc⟩ := R.joinedListing_limit ok labels D E p q m k hh U V
  obtain ⟨b,j,hb⟩ := recordPrice_scale (2*encoderConstant r (Fintype.card A) (R.height-1))
  refine ⟨c*b,i+j,?_⟩
  intro t ht B hB hr
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro W hw hp hs a n
  obtain ⟨y,z,hy,hz,he,hcost⟩ := hc t ht hB hr W hw hp hs
  have ha : 0 < a := Fintype.card_pos
  have hn : B.level.n ≤ n :=
    (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨y,z,hy,hz,he,R.listing_trace ok labels D E p q m k hh U V t ht hr W hw hp hs z hz,
    (Nat.mul_le_mul hcost (hb n B.level.n hn)).trans_eq ?_⟩
  rw [pow_add]
  ring

end QLDPCEncoding.AddressLevel.Recipe
