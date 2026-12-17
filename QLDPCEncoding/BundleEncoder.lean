import QLDPCEncoding.PairedInverses
import QLDPCEncoding.FaceSchedule
import QLDPCEncoding.FastEncoding

namespace QLDPCEncoding.AddressLevel.Recipe.Bundle
open FastLine AdditiveFFT TailProjection QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
attribute [local instance] AddressLevel.eqX
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {t : ℕ} {R : Recipe A} (B : Bundle I t R)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)

def encode :=
  letI := B.issued.finite
  letI := B.level.ops.group B.issued.legal
  match B.both rows labels D E with
  | none => none
  | some (x,z) =>
    let d := (Equiv.refl I).prodCongr (Equiv.refl B.level.X)
    D.faceSchedule E p q m k rows labels B.level.order B.level.label
      (relabelRows d x) (relabelRows d z)

noncomputable local instance freeCount {ι : Type} [Finite ι] (S T : Set ι) :
    Fintype (FreeSites S T) := Fintype.ofFinite _

noncomputable def Scheduled {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {L : PairedLabels A G} (P : SystematicNativePivot L H)
    (Q : SystematicNativePivot L.reverseTranslations J)
    {M N : Type} [Fintype M] [Fintype N]
    (KA : Module.Basis M Bit H.mulVecLin.ker) (KB : Module.Basis N Bit J.mulVecLin.ker)
    (h : ℕ) (result : Option (List (List (CNOT (Face A A G))))) : Prop :=
    let Δ := Fintype.card A
    let r := Fintype.card I
    let g := Fintype.card G
    let v := r * (Δ-r) * Δ
    ∃ layers a b, result = some layers ∧ PivotEstimate r Δ h g a ∧ PivotEstimate r Δ h g b ∧
      CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L L H J KA) (nativeXChecks L L H J KB)
          (nativeChecks_orthogonal L L H J KA KB)).code.carrier ∧
      Nat.card (systematicXSites P Q) + layers.flatten.length ≤
        4*Δ*(a.gates+b.gates) + (Δ^2 + 2*Δ*(2*v+2*r+Δ^2))*g ∧
      1 + layers.length ≤ 4*Δ*(a.depth+b.depth) + (1+2*Δ*(2*v+2)+2*Δ^2)

set_option maxHeartbeats 1200000 in
theorem encode_spec {M N : Type} [Fintype M] [Fintype N]
    (KA : Module.Basis M Bit H.mulVecLin.ker) (KB : Module.Basis N Bit J.mulVecLin.ker)
    (hh : 0 < R.height) (ht : Fintype.card I ≤ t)
    (hr : 2*Fintype.card I ≤ Fintype.card A)
    (hc : (1+workFactor 80 (R.height-1))+2 ≤ 2*(Fintype.card A-1)) :
    letI := B.issued.finite
    letI := B.level.ops.group B.issued.legal
    ∀ (L : PairedLabels A B.level.X) (hf : L.inverse = flip) (hG : IsPGroup 2 B.level.X),
      (∀ i, B.level.label i = L.generator i) →
      Scheduled (D.atGroup L hf hG) (E.atGroup L.reverseTranslations hf hG)
        KA KB (R.height-1) (B.encode rows labels D E p q m k) := by
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro L hf hG he
  obtain ⟨x,z,a,b,eq,hx,hz,hest⟩ := B.both_spec rows labels hh L hf hG
    (Equiv.refl _) (B.level.ops.self B.issued.legal) D E he
  obtain ⟨ha,hb⟩ := hest ht
  have fit (u : Cost) (hu : PivotEstimate (Fintype.card I) (Fintype.card A)
      (R.height-1) (Fintype.card B.level.X) u) :
      2*Fintype.card (I × B.level.X) + u.work ≤
        (Fintype.card A-1)*Fintype.card (A × B.level.X) := by
    obtain ⟨_,_,_,_,_,_,hw,_⟩ := hu
    simp only [Fintype.card_prod]
    let r := Fintype.card I
    let g := Fintype.card B.level.X
    let Δ := Fintype.card A
    calc
      _ ≤ ((1+workFactor 80 (R.height-1))+2)*(r*g) := by
        rw [add_mul]
        exact (Nat.add_le_add_left hw (2*(r*g))).trans_eq (Nat.add_comm _ _)
      _ ≤ 2*(Δ-1)*(r*g) := Nat.mul_le_mul_right _ hc
      _ = (Δ-1)*(2*r*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
  obtain ⟨l,hl,hv,hi,hg,hd⟩ := D.faceSchedule_spec E p q m k rows labels B.level.order
    B.level.label _ _ L hf hG he a b hx hz (fit a ha) (fit b hb)
  refine ⟨l,a,b,?_,ha,hb,hv,hi,nativeFromSchedule _ _ KA KB a b l hv hi hg hd⟩
  unfold encode
  rw [eq]
  exact hl

end QLDPCEncoding.AddressLevel.Recipe.Bundle
