import QLDPCEncoding.FastEncoding
import QLDPCEncoding.EncoderExponent

namespace QLDPCEncoding.FastLine
open DegreeCorrection
noncomputable section

variable {G I A : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {L : PairedLabels A G} {H : Matrix I A Bit}

theorem normalized (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    reduce I G ((inverseAugmentationUnit M)*M).val = 1 := by
  let F : Matrix I I (MonoidAlgebra Bit G) →+* Matrix I I Bit := (augmentation (E := G)).toRingHom.mapMatrix
  let U := Units.map F.toMonoidHom M
  have h : F (inverseAugmentationUnit M).val = (U⁻¹).val := by
    ext i j
    exact (augmentation (E := G)).commutes ((U⁻¹).val i j)
  change F ((inverseAugmentationUnit M).val*M.val) = 1
  rw [map_mul,h]
  exact U.inv_val

theorem binaryTerms (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    (translationTerms (inverseAugmentationUnit M).val).length ≤ Fintype.card I*Fintype.card I := by
  apply le_trans (length_translationTerms_le _ {1} ?_) (by simp)
  intro i j g hg
  let U := Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom M
  change (MonoidAlgebra.single (1:G) ((U⁻¹).val i j)).coeff g = 0
  simp only [Finset.mem_singleton] at hg
  simp [Ne.symm hg]

def lineConstant (r Δ k : ℕ) := 2*(r*r)+factor (allowance (r*r*Δ) k)*r +
  factor (allowance (r*r*Δ) k)

theorem normalizationBudget {r g Δ k f m a : ℕ} (b : Cost)
    (ha : a ≤ r*r) (hw : b.work ≤ workFactor 80 k*(r*g))
    (hg : b.gates ≤ factor (allowance (r*r*Δ) k)*(r*g*f))
    (hd : b.depth ≤ factor (allowance (r*r*Δ) k)*m) :
    let C := lineConstant r Δ k
    let z := Cost.thenDo ⟨a*g,a,0⟩ b (r*g)
    z.work ≤ (1+workFactor 80 k)*(r*g) ∧ z.gates ≤ C*g*(1+f) ∧ z.depth ≤ C*(1+m) := by
  intro C z
  refine ⟨?_,?_,?_⟩
  · change r*g+(0+b.work) ≤ _
    rw [add_mul,one_mul,zero_add]
    exact Nat.add_le_add_left hw _
  · change 2*(a*g)+b.gates ≤ _
    apply (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g ha)) hg).trans
    unfold C lineConstant
    simp only [add_mul,mul_add,mul_one]
    ring_nf
    omega
  · change 2*a+b.depth ≤ _
    apply (Nat.add_le_add (Nat.mul_le_mul_left 2 ha) hd).trans
    unfold C lineConstant
    simp only [add_mul,mul_add,mul_one]
    omega

theorem pivotCircuit (P : SystematicNativePivot L H) (k f m : ℕ)
    (h : Realized (inverseAugmentationUnit P.pivot*P.pivot) k
      (factor (allowance (Fintype.card I*Fintype.card I*Fintype.card A) k)*
      (Fintype.card I*Fintype.card G*f))
      (factor (allowance (Fintype.card I*Fintype.card I*Fintype.card A) k)*m)) :
    let r := Fintype.card I
    let g := Fintype.card G
    let C := lineConstant r (Fintype.card A) k
    ∃ a : Cost, Implements (regularLine (P.pivot⁻¹).val) a ∧
      a.work ≤ (1+workFactor 80 k)*(r*g) ∧ a.gates ≤ C*g*(1+f) ∧ a.depth ≤ C*(1+m) := by
  intro r g C
  let U := inverseAugmentationUnit P.pivot
  obtain ⟨b,hb,hw,hg,hd⟩ := h
  have hc := (sparse U.val).thenDo hb
  have he : (regularLine ((U*P.pivot)⁻¹).val * regularLine U.val) =
      regularLine (P.pivot⁻¹).val := by
    have eq : ((U*P.pivot)⁻¹).val*U.val = (P.pivot⁻¹).val := by
      rw [← Units.val_mul,mul_inv_rev,inv_mul_cancel_right]
    rw [← eq,regularLine_mul]
    rfl
  rw [he,Fintype.card_prod] at hc
  exact ⟨_,hc,normalizationBudget b (binaryTerms P.pivot) hw.bound hg hd⟩

theorem pivotTerms (P : SystematicNativePivot L H) :
    (translationTerms (inverseAugmentationUnit P.pivot*P.pivot).val).length ≤
      Fintype.card I*Fintype.card I*Fintype.card A := by
  let U := Units.map (augmentation (E := G)).toRingHom.mapMatrix.toMonoidHom P.pivot
  rw [Units.val_mul,P.pivot_eq]
  exact normalizedShiftedBlock_terms_le L H _ (U⁻¹).val

end
end QLDPCEncoding.FastLine
