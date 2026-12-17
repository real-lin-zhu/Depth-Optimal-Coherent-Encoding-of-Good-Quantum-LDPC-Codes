import QLDPCEncoding.DigitOutput
import QLDPCEncoding.JoinedLimit
import QLDPCEncoding.CheckStreams

namespace QLDPCEncoding.AddressLevel
open FastLine TailProjection
attribute [local instance] AddressLevel.eqX
variable {A : Type} [Fintype A] [DecidableEq A] {r b f height : ℕ}
  {Y : ℕ → Type} [∀ t, Group (Y t)] [∀ t, Fintype (Y t)]
  (H J : Matrix (Fin r) A Bit) (U : Module.Basis (Fin b) Bit H.mulVecLin.ker)
  (V : Module.Basis (Fin f) Bit J.mulVecLin.ker)
  (L : ∀ t, PairedLabels A (Y t))

/-- One fixed address recipe, label order and two local pivot patterns
give the binary check and circuit listing for every sufficiently large
truncation index. Decoding equivalences only occur in the specification. -/
def IndexedInverses (height : ℕ) : Prop :=
  ∃ (_ : Nonempty (Fin r)) (R : Recipe A) (ok : R.Sound)
    (labels : Fin (Fintype.card A) ≃ A) (D : PivotPattern (L 0).inverse H)
    (E : PivotPattern (L 0).inverse J) (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange) (C d : ℕ),
    R.height = height ∧ ∀ (t : ℕ) (ht : 256 ≤ t),
      let _ : DecidableEq (Y t) := Classical.decEq _
      let B := R.assemble (Equiv.refl (Fin r)) t ht ok
      (Fintype.card (Fin r) ≤ t →
        letI := B.issued.finite
        letI := B.level.ops.group B.issued.legal
        ∃ (W : PairedLabels A B.level.X) (hw : (W.inverse : A → A) = (L 0).inverse)
          (hp : IsPGroup 2 B.level.X),
          W.generator = B.level.label ∧
          CheckListing B.level labels (L 0).inverse H J W U V ∧
          R.Outputs ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t ht ∧
          (let a := Fintype.card A
           let n := a*(a*B.level.n)
           ∃ y z,
             R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
             R.digitOutput ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some z ∧
             z.value = y.value ∧
             z.work ≤ Recipe.digitConstant (streamConstant r b f a (R.height-1)) R.height*n*
               (1+Nat.log 2 n)^3) ∧
          (let a := Fintype.card A
           let n := a*(a*B.level.n)
           ∃ y z,
             R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
             R.joinedListing ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val)
               (2*encoderConstant r a (R.height-1)) t = some z ∧
             z.value = y.value ∧
             R.ListingTrace ok labels D E t ht z.work ∧
             z.work * NumericRows.recordPrice
               (Recipe.scheduleWidth (2*encoderConstant r a (R.height-1)) n B.level.n) ≤
               C*n*(1+Nat.log 2 n)^d) ∧
          Recipe.Bundle.Scheduled (D.atGroup W hw hp) (E.atGroup W.reverseTranslations hw hp)
            U V (R.height-1) (B.encode (AdditiveFFT.cardOrder (Equiv.refl (Fin r))) labels D E p q m k)) ∧
      CheckListing B.level labels (L 0).inverse H J (L t) U V ∧
      ∃ (e : B.level.X ≃ Y t) (hf : ((L t).inverse : A → A) = (L 0).inverse) (hG : IsPGroup 2 (Y t)),
        B.level.ops.Models e ∧ (∀ i, e (B.level.label i) = (L t).generator i) ∧
        let d := (Equiv.refl (Fin r)).prodCongr e
        ∃ x z u v, B.both (Equiv.refl (Fin r)) labels D E = some (x,z) ∧
          Issued (relabelRows d x) (regularLine ((D.atGroup (L t) hf hG).pivot⁻¹).val) u ∧
          Issued (relabelRows d z)
            (regularLine ((E.atGroup (L t).reverseTranslations hf hG).pivot⁻¹).val) v ∧
          (Fintype.card (Fin r) ≤ t →
            PivotEstimate (Fintype.card (Fin r)) (Fintype.card A) (R.height-1) (Fintype.card (Y t)) u ∧
            PivotEstimate (Fintype.card (Fin r)) (Fintype.card A) (R.height-1) (Fintype.card (Y t)) v)

theorem Generated.indexed (gen : Generated (H := Y) (fun t => (L t).generator) height)
    (hh : 0 < height) (hr : 0 < r)
    (hd : 2*r ≤ Fintype.card A)
    (hcapa : 1+workFactor 80 (height-1)+2 ≤ 2*(Fintype.card A-1))
    (hf : ∀ t, ((L t).inverse : A → A) = (L 0).inverse) (hG : ∀ t, IsPGroup 2 (Y t))
    (hH : Function.Surjective (augmentedEndpointStack (L 0) H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack (L 0).reverseTranslations J).mulVec) :
    IndexedInverses H J U V L height := by
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨P⟩ := exists_systematicNativePivot (hG 0) (L 0) H hH
  obtain ⟨Q⟩ := exists_systematicNativePivot (hG 0) (L 0).reverseTranslations J hJ
  obtain ⟨R,hR,ok,hs⟩ := gen
  let labels := (Fintype.equivFin A).symm
  let D := PivotPattern.ofPivot P
  let E := PivotPattern.ofPivot Q
  obtain ⟨p⟩ := D.hasSplit (L 0) rfl (hG 0)
  obtain ⟨q⟩ := E.hasSplit (L 0).reverseTranslations rfl (hG 0)
  obtain ⟨m⟩ := LocalPlan.exists_plan D.localChange⁻¹
  obtain ⟨k⟩ := LocalPlan.exists_plan E.localChange
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C,d,hjoined⟩ := R.pricedListing_limit ok labels D E p q m k (by rw [hR]; exact hh) U V
  refine ⟨inferInstance,R,ok,labels,D,E,p,q,m,k,C,d,hR,?_⟩
  intro t ht
  let _ : DecidableEq (Y t) := Classical.decEq _
  let B := R.assemble (Equiv.refl (Fin r)) t ht ok
  obtain ⟨Z,hz,hv,hbounded⟩ := hs t
  have he : Z = B.level := Option.some.inj (hz.symm.trans B.numbered)
  subst Z
  have hc := checks B.level labels (L 0).inverse H J (L t) U V hv (hf t).symm
  obtain ⟨e,ho,hg⟩ := hv
  refine ⟨?_,hc,e,hf t,hG t,ho,hg,B.both_spec (Equiv.refl (Fin r)) labels (by omega)
    (L t) (hf t) (hG t) e ho D E hg⟩
  intro hrt
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  let W : PairedLabels A B.level.X := {
    generator := B.level.label
    inverse := (L 0).inverse
    involutive := (L 0).involutive
    different := (L 0).different
    generator_inverse := by
      intro i
      apply e.injective
      change e (B.level.label _) = e (B.level.ops.inv _)
      rw [ho.inv,hg,hg,← (L t).generator_inverse,congrFun (hf t) i] }
  let f := B.level.ops.decode e ho
  have hp : IsPGroup 2 B.level.X := (hG t).of_surjective f.symm.toMonoidHom f.symm.surjective
  have hw : B.level.Represents W.generator :=
    ⟨Equiv.refl _,B.level.ops.self B.issued.legal,fun _ => rfl⟩
  refine ⟨W,rfl,hp,rfl,checks B.level labels (L 0).inverse H J W U V hw rfl,?_⟩
  have hsched := B.encode_spec (AdditiveFFT.cardOrder (Equiv.refl (Fin r))) labels D E p q m k U V (by omega) hrt
    (by simpa only [Fintype.card_fin] using hd) (by rw [hR]; exact hcapa) W rfl hp (fun _ => rfl)
  refine ⟨R.output_spec ok labels D E p q m k _ _ t ht ?_,
    R.digitOutput_bound ok labels D E p q m k t ht U V (by omega) W rfl hp hsched,
    hjoined t ht hbounded (by simpa using hrt) W rfl hp hsched,hsched⟩
  obtain ⟨ls,_,_,hl,_⟩ := hsched
  exact Option.isSome_iff_exists.mpr ⟨ls,hl⟩

end QLDPCEncoding.AddressLevel
