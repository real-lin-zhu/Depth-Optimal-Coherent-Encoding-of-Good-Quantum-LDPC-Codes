import QLDPCEncoding.LabelledLine
import QLDPCEncoding.RegularLine

/-!
# Opposite regular line algebras

The left and right group actions commute on the same address. Their
rectangular line matrices retain that property under transpose.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {G : Type*} [Group G]

private def leftTranslationHom : G →* Module.End Bit (Bits G) where
  toFun := leftShift
  map_one' := by
    apply LinearMap.ext
    intro x
    funext g
    change x ((1 : G)⁻¹ * g) = x g
    simp
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    funext g
    change x ((s * t)⁻¹ * g) = x (t⁻¹ * (s⁻¹ * g))
    simp [mul_assoc]

private def rightTranslationHom : G →* Module.End Bit (Bits G) where
  toFun s := rightShift s⁻¹
  map_one' := by
    apply LinearMap.ext
    intro x
    funext g
    change x (g * ((1 : G)⁻¹)⁻¹) = x g
    simp
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    funext g
    change x (g * ((s * t)⁻¹)⁻¹) = x ((g * (s⁻¹)⁻¹) * (t⁻¹)⁻¹)
    simp [mul_assoc]

/-- The action of one left block of group-algebra coefficients. -/
def leftCoefficient : MonoidAlgebra Bit G →ₐ[Bit] Module.End Bit (Bits G) :=
  MonoidAlgebra.lift Bit _ G leftTranslationHom

/-- The action of one right block, written in reversed address coordinates. -/
def rightCoefficient : MonoidAlgebra Bit G →ₐ[Bit] Module.End Bit (Bits G) :=
  MonoidAlgebra.lift Bit _ G rightTranslationHom

@[simp] theorem leftCoefficient_of (s : G) :
    leftCoefficient (MonoidAlgebra.of Bit G s) = leftShift s := by
  rw [leftCoefficient, MonoidAlgebra.lift_of]
  rfl

@[simp] theorem rightCoefficient_of (s : G) :
    rightCoefficient (MonoidAlgebra.of Bit G s) = rightShift s⁻¹ := by
  rw [rightCoefficient, MonoidAlgebra.lift_of]
  rfl

theorem leftCoefficient_commute_rightCoefficient (a b : MonoidAlgebra Bit G) :
    Commute (leftCoefficient a) (rightCoefficient b) := by
  induction a using MonoidAlgebra.induction_on with
  | of s =>
    rw [leftCoefficient_of]
    induction b using MonoidAlgebra.induction_on with
    | of t => simpa only [rightCoefficient_of] using leftShift_commute_rightShift s t⁻¹
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | smul c x hx => rw [map_smul]; exact hx.smul_right c
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | smul c x hx => rw [map_smul]; exact hx.smul_left c

private theorem leftCoefficient_mul (a w : MonoidAlgebra Bit G) (g : G) :
    leftCoefficient a w.coeff g = (a * w).coeff g := by
  induction a using MonoidAlgebra.induction_on with
  | of s =>
    rw [leftCoefficient_of]
    change w.coeff (s⁻¹ * g) = (MonoidAlgebra.single s 1 * w).coeff g
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | smul c x hx =>
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_mul_assoc,
      MonoidAlgebra.coeff_smul_apply, hx]

private theorem rightCoefficient_eq_left (a : MonoidAlgebra Bit G) (x : Bits G) (g : G) :
    rightCoefficient a x g = leftCoefficient a (fun h => x h⁻¹) g⁻¹ := by
  induction a using MonoidAlgebra.induction_on with
  | of s =>
    rw [rightCoefficient_of, leftCoefficient_of]
    change x (g * (s⁻¹)⁻¹) = x ((s⁻¹ * g⁻¹)⁻¹)
    simp
  | add x' y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | smul c x' hx => simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, hx]

variable {A B C D : Type*}

/-- Reindex a line by inversion of the group address. -/
def reverseAddress : Line A G ≃ₗ[Bit] Line A G :=
  LinearEquiv.funCongrLeft Bit Bit ((Equiv.refl A).prodCongr (Equiv.inv G))

@[simp] theorem reverseAddress_apply (x : Line A G) (a : A) (g : G) :
    reverseAddress x (a, g) = x (a, g⁻¹) := rfl

@[simp] theorem reverseAddress_symm_apply (x : Line A G) (a : A) (g : G) :
    reverseAddress.symm x (a, g) = x (a, g⁻¹) := rfl

variable [Finite G] [Fintype A] [Fintype B]

theorem regularLine_eq_blockLine (M : Matrix C A (MonoidAlgebra Bit G)) :
    regularLine M = blockLine (fun c a => leftCoefficient (M c a)) := by
  apply LinearMap.ext
  intro x
  funext ⟨c, g⟩
  change (∑ a, M c a * lineOfCoefficients.symm x a).coeff g =
    ∑ a, leftCoefficient (M c a) (fun h => x (a, h)) g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact (leftCoefficient_mul (M c a) (lineOfCoefficients.symm x a) g).symm

/-- Right regular action on a labelled line. -/
def rightRegularLine (N : Matrix D B (MonoidAlgebra Bit G)) : Line B G →ₗ[Bit] Line D G :=
  reverseAddress.toLinearMap.comp ((regularLine N).comp reverseAddress.toLinearMap)

/-- The right regular action preserves composition and powers on square matrices. -/
def rightRegularLineHom [DecidableEq B] :
    Matrix B B (MonoidAlgebra Bit G) →+* Module.End Bit (Line B G) :=
  (reverseAddress (A := B) (G := G)).conjRingEquiv.toRingHom.comp regularLineHom

@[simp] theorem rightRegularLineHom_apply [DecidableEq B] (N : Matrix B B (MonoidAlgebra Bit G)) :
    rightRegularLineHom N = rightRegularLine N := rfl

theorem rightRegularLine_mul (M : Matrix C B (MonoidAlgebra Bit G))
    (N : Matrix B A (MonoidAlgebra Bit G)) :
    rightRegularLine (M * N) = (rightRegularLine M).comp (rightRegularLine N) := by
  apply LinearMap.ext
  intro x
  change reverseAddress (regularLine (M * N) (reverseAddress x)) =
    reverseAddress (regularLine M (reverseAddress (reverseAddress (regularLine N (reverseAddress x)))))
  have he (y : Line B G) : reverseAddress (reverseAddress y) = y := by
    funext ⟨i, g⟩
    simp only [reverseAddress_apply, inv_inv]
  rw [he, regularLine_mul, LinearMap.comp_apply]

theorem rightRegularLine_eq_blockLine (N : Matrix D B (MonoidAlgebra Bit G)) :
    rightRegularLine N = blockLine (fun d b => rightCoefficient (N d b)) := by
  rw [rightRegularLine, regularLine_eq_blockLine]
  apply LinearMap.ext
  intro x
  funext ⟨d, g⟩
  change (∑ b, leftCoefficient (N d b) (fun h => x (b, h⁻¹)) g⁻¹) =
    ∑ b, rightCoefficient (N d b) (fun h => x (b, h)) g
  apply Finset.sum_congr rfl
  intro b _
  exact (rightCoefficient_eq_left (N d b) (fun h => x (b, h)) g).symm

theorem regularLines_commute
    (M : Matrix C A (MonoidAlgebra Bit G)) (N : Matrix D B (MonoidAlgebra Bit G)) :
    (leftLine (regularLine M)).comp (rightLine (rightRegularLine N)) =
      (rightLine (rightRegularLine N)).comp (leftLine (regularLine M)) := by
  rw [regularLine_eq_blockLine, rightRegularLine_eq_blockLine]
  exact blockLine_left_right_commute _ _ fun c a d b =>
    leftCoefficient_commute_rightCoefficient (M c a) (N d b)

/-- Invertible right regular action, in the physical address coordinates. -/
def rightRegularLineUnit [DecidableEq B] (U : (Matrix B B (MonoidAlgebra Bit G))ˣ) :
    Line B G ≃ₗ[Bit] Line B G :=
  (reverseAddress.trans (regularLineUnit U)).trans reverseAddress

theorem rightRegularLineUnit_toLinearMap [DecidableEq B]
    (U : (Matrix B B (MonoidAlgebra Bit G))ˣ) :
    (rightRegularLineUnit U).toLinearMap = rightRegularLine U.val := rfl

theorem rightRegularLineUnit_symm_toLinearMap [DecidableEq B]
    (U : (Matrix B B (MonoidAlgebra Bit G))ˣ) :
    (rightRegularLineUnit U).symm.toLinearMap = rightRegularLine (U⁻¹).val := rfl

section Transposes

variable [Fintype C] [Fintype D] [Fintype G]

private theorem transpose_add (T S : Module.End Bit (Bits G)) :
    transpose (T + S) = transpose T + transpose S := by
  apply transpose_eq
  intro y x
  simp only [LinearMap.add_apply, wordPairing_apply, add_dotProduct, dotProduct_add]
  exact congrArg₂ (· + ·) (wordPairing_wordLinearMapTranspose T y x)
    (wordPairing_wordLinearMapTranspose S y x)

private theorem transpose_smul (r : Bit) (T : Module.End Bit (Bits G)) :
    transpose (r • T) = r • transpose T := by
  apply transpose_eq
  intro y x
  simp only [LinearMap.smul_apply, wordPairing_apply, smul_dotProduct, dotProduct_smul]
  exact congrArg (r • ·) (wordPairing_wordLinearMapTranspose T y x)

private theorem transpose_leftShift (s : G) : transpose (leftShift s) = leftShift s⁻¹ := by
  apply transpose_eq
  intro y x
  change (∑ g, y ((s⁻¹)⁻¹ * g) * x g) = ∑ g, y g * x (s⁻¹ * g)
  have h := Equiv.sum_comp (Equiv.mulLeft s⁻¹) (fun g => y (s * g) * x g)
  change (∑ g, y (s * (s⁻¹ * g)) * x (s⁻¹ * g)) = ∑ g, y (s * g) * x g at h
  simpa only [inv_inv, mul_inv_cancel_left] using h.symm

private theorem transpose_rightShift (s : G) : transpose (rightShift s) = rightShift s⁻¹ := by
  apply transpose_eq
  intro y x
  change (∑ g, y (g * (s⁻¹)⁻¹) * x g) = ∑ g, y g * x (g * s⁻¹)
  have h := Equiv.sum_comp (Equiv.mulRight s⁻¹) (fun g => y (g * s) * x g)
  change (∑ g, y ((g * s⁻¹) * s) * x (g * s⁻¹)) = ∑ g, y (g * s) * x g at h
  simpa only [inv_inv, inv_mul_cancel_right] using h.symm

private theorem coefficient_transpose_closed
    (T : MonoidAlgebra Bit G →ₐ[Bit] Module.End Bit (Bits G))
    (hT : ∀ s : G, transpose (T (MonoidAlgebra.of Bit G s)) =
      T (MonoidAlgebra.of Bit G s⁻¹)) (x : MonoidAlgebra Bit G) :
    ∃ y : MonoidAlgebra Bit G, transpose (T x) = T y := by
  induction x using MonoidAlgebra.induction_on with
  | of s => exact ⟨MonoidAlgebra.of Bit G s⁻¹, hT s⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, transpose_add, ha, hb]⟩
  | smul r a ha =>
    obtain ⟨a', ha⟩ := ha
    exact ⟨r • a', by rw [map_smul, map_smul, transpose_smul, ha]⟩

theorem transpose_blockLine (T : C → A → Module.End Bit (Bits G)) :
    transpose (blockLine T) = blockLine (fun a c => transpose (T c a)) := by
  apply transpose_eq
  intro y x
  change (∑ p : A × G, (∑ c, transpose (T c p.1) (fun h => y (c, h)) p.2) * x p) =
    ∑ p : C × G, y p * ∑ a, T p.1 a (fun h => x (a, h)) p.2
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ c, ∑ g, transpose (T c a) (fun h => y (c, h)) g * x (a, g) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ c, ∑ g, y (c, g) * T c a (fun h => x (a, h)) g := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      exact wordPairing_wordLinearMapTranspose (T c a) (fun h => y (c, h)) (fun h => x (a, h))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

/-- The left regular block algebra is closed under rectangular transpose. -/
theorem transpose_regularLine (M : Matrix C A (MonoidAlgebra Bit G)) :
    ∃ N : Matrix A C (MonoidAlgebra Bit G), transpose (regularLine M) = regularLine N := by
  classical
  have h (a : A) (c : C) := coefficient_transpose_closed (G := G) leftCoefficient
    (fun s => by rw [leftCoefficient_of, leftCoefficient_of, transpose_leftShift]) (M c a)
  choose N hN using h
  refine ⟨Matrix.of N, ?_⟩
  rw [regularLine_eq_blockLine, transpose_blockLine, regularLine_eq_blockLine]
  simp_rw [Matrix.of_apply, hN]

/-- The right regular block algebra is closed under rectangular transpose. -/
theorem transpose_rightRegularLine (M : Matrix D B (MonoidAlgebra Bit G)) :
    ∃ N : Matrix B D (MonoidAlgebra Bit G), transpose (rightRegularLine M) = rightRegularLine N := by
  classical
  have h (b : B) (d : D) := coefficient_transpose_closed (G := G) rightCoefficient
    (fun s => by rw [rightCoefficient_of, rightCoefficient_of, transpose_rightShift]) (M d b)
  choose N hN using h
  refine ⟨Matrix.of N, ?_⟩
  rw [rightRegularLine_eq_blockLine, transpose_blockLine, rightRegularLine_eq_blockLine]
  simp_rw [Matrix.of_apply, hN]

end Transposes

end

end QLDPCEncoding
