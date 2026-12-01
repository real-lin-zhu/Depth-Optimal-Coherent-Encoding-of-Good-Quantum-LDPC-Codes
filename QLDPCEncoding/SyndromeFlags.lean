import QLDPCEncoding.Quantum
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Module

/-!
# Coherent check extraction into existing flags

Each flag undergoes a Hadamard, a controlled check and a Hadamard.
On an eigenstate of the check this adds the eigenvalue bit to the flag.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

variable {κ V : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module ℂ V]

private def flipFlag (a : κ) (r : Bits κ) : Bits κ := Function.update r a (r a + 1)

@[simp] private theorem flipFlag_here (a : κ) (r : Bits κ) : flipFlag a r a = r a + 1 := by
  simp [flipFlag]

@[simp] private theorem flipFlag_twice (a : κ) (r : Bits κ) : flipFlag a (flipFlag a r) = r := by
  funext k
  by_cases h : k = a
  · subst k
    simp [add_assoc, bit_add_self]
  · simp [flipFlag, Function.update_of_ne h]

private theorem flipFlag_elsewhere {a b : κ} (h : b ≠ a) (r : Bits κ) : flipFlag a r b = r b := by
  exact Function.update_of_ne h _ _

private theorem flipFlag_commute {a b : κ} (h : a ≠ b) (r : Bits κ) :
    flipFlag a (flipFlag b r) = flipFlag b (flipFlag a r) := by
  funext c
  by_cases ha : c = a
  · subst c
    simp only [flipFlag_here, flipFlag_elsewhere h]
  · by_cases hb : c = b
    · subst c
      simp only [flipFlag_here, flipFlag_elsewhere h.symm]
    · simp only [flipFlag_elsewhere ha, flipFlag_elsewhere hb]

private def flagScale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem flagScale_sq : flagScale * flagScale = (2 : ℂ)⁻¹ := by
  rw [flagScale, ← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The one-qubit Hadamard at position `a` of the flag register. -/
def flagHadamard (a : κ) : Module.End ℂ (Qubit.QubitRegister κ) :=
  (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.constr ℂ fun r =>
    flagScale • (binaryPhaseScalar (r a) • ket κ r + ket κ (flipFlag a r))

theorem flagHadamard_on_ket (a : κ) (r : Bits κ) :
    flagHadamard a (ket κ r) = flagScale • (binaryPhaseScalar (r a) • ket κ r + ket κ (flipFlag a r)) :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis ℂ _ r

private theorem flagHadamard_on_tmul (a : κ) (r : Bits κ) (v : V) :
    TensorProduct.map (flagHadamard a) LinearMap.id (ket κ r ⊗ₜ[ℂ] v) =
      flagScale • (binaryPhaseScalar (r a) • (ket κ r ⊗ₜ[ℂ] v) + ket κ (flipFlag a r) ⊗ₜ[ℂ] v) := by
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, flagHadamard_on_ket,
    ← TensorProduct.smul_tmul', TensorProduct.add_tmul]

theorem flagHadamard_commute {a b : κ} (h : a ≠ b) : Commute (flagHadamard a) (flagHadamard b) := by
  change flagHadamard a * flagHadamard b = flagHadamard b * flagHadamard a
  apply (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.ext
  intro r
  change flagHadamard a (flagHadamard b (ket κ r)) = flagHadamard b (flagHadamard a (ket κ r))
  simp only [flagHadamard_on_ket, map_add, map_smul, flipFlag_elsewhere h, flipFlag_elsewhere h.symm,
    flipFlag_commute h]
  module

private def flagProjection (a : κ) (b : Bit) : Module.End ℂ (Qubit.QubitRegister κ) :=
  (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.constr ℂ fun r => if r a = b then ket κ r else 0

private theorem flagProjection_on_ket (a : κ) (b : Bit) (r : Bits κ) :
    flagProjection a b (ket κ r) = if r a = b then ket κ r else 0 :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis ℂ _ r

/-- Select the check operator only when flag `a` is one. -/
def flagControlled (a : κ) (S : Module.End ℂ V) : Module.End ℂ (Qubit.QubitRegister κ ⊗[ℂ] V) :=
  TensorProduct.map (flagProjection a 0) LinearMap.id + TensorProduct.map (flagProjection a 1) S

theorem flagControlled_on_tmul (a : κ) (S : Module.End ℂ V) (r : Bits κ) (v : V) :
    flagControlled a S (ket κ r ⊗ₜ[ℂ] v) = ket κ r ⊗ₜ[ℂ] (if r a = 0 then v else S v) := by
  simp only [flagControlled, LinearMap.add_apply, TensorProduct.map_tmul, flagProjection_on_ket,
    LinearMap.id_apply]
  by_cases hb : r a = 0
  · simp [hb]
  · simp [zmod_two_eq_one_of_ne_zero hb]

theorem flagHadamard_controlled_commute {a b : κ} (h : a ≠ b) (S : Module.End ℂ V) :
    Commute (TensorProduct.map (flagHadamard a) (LinearMap.id : Module.End ℂ V)) (flagControlled b S) := by
  unfold Commute SemiconjBy
  apply TensorProduct.ext
  apply (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.ext
  intro r
  apply LinearMap.ext
  intro v
  change TensorProduct.map (flagHadamard a) LinearMap.id (flagControlled b S (ket κ r ⊗ₜ[ℂ] v)) =
    flagControlled b S (TensorProduct.map (flagHadamard a) LinearMap.id (ket κ r ⊗ₜ[ℂ] v))
  simp only [flagControlled_on_tmul, flagHadamard_on_tmul, map_add, map_smul, flipFlag_elsewhere h.symm]

theorem flagControlled_commute (a b : κ) {S T : Module.End ℂ V} (h : Commute S T) :
    Commute (flagControlled a S) (flagControlled b T) := by
  unfold Commute SemiconjBy
  apply TensorProduct.ext
  apply (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.ext
  intro r
  apply LinearMap.ext
  intro v
  change flagControlled a S (flagControlled b T (ket κ r ⊗ₜ[ℂ] v)) =
    flagControlled b T (flagControlled a S (ket κ r ⊗ₜ[ℂ] v))
  have he : S (T v) = T (S v) := DFunLike.congr_fun h.eq v
  by_cases ha : r a = 0 <;> by_cases hb : r b = 0 <;>
    simp only [flagControlled_on_tmul, if_pos, if_neg, ha, hb, eq_self, if_true, if_false, he]

private def flagWordProjection (s : Bits κ) : Module.End ℂ (Qubit.QubitRegister κ) :=
  (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis.constr ℂ fun r => if s = r then ket κ r else 0

private theorem flagWordProjection_on_ket (s r : Bits κ) :
    flagWordProjection s (ket κ r) = if s = r then ket κ r else 0 :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits κ) ℂ).toBasis ℂ _ r

/-- Use the complete input word as the control and preserve that word. -/
def flagControlledWord (T : Bits κ → Module.End ℂ V) : Module.End ℂ (Qubit.QubitRegister κ ⊗[ℂ] V) :=
  ∑ s, TensorProduct.map (flagWordProjection s) (T s)

theorem flagControlledWord_on_tmul (T : Bits κ → Module.End ℂ V) (r : Bits κ) (v : V) :
    flagControlledWord T (ket κ r ⊗ₜ[ℂ] v) = ket κ r ⊗ₜ[ℂ] T r v := by
  rw [flagControlledWord, LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, flagWordProjection_on_ket]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

def flagReadoutWord (a : κ) (b : Bit) (r : Bits κ) : Bits κ := if b = 0 then r else flipFlag a r

theorem flagReadoutWord_apply (a k : κ) (b : Bit) (r : Bits κ) :
    flagReadoutWord a b r k = r k + if k = a then b else 0 := by
  by_cases hb : b = 0
  · simp [flagReadoutWord, hb]
  · have h₁ : b = 1 := zmod_two_eq_one_of_ne_zero hb
    subst b
    by_cases h : k = a
    · subst k
      simp [flagReadoutWord]
    · simp [flagReadoutWord, flipFlag, h]

/-- The Hadamard, controlled check, Hadamard sequence for one check. -/
def extractNativeCheck (a : κ) (S : Module.End ℂ V) : Module.End ℂ (Qubit.QubitRegister κ ⊗[ℂ] V) :=
  let H := TensorProduct.map (flagHadamard a) (LinearMap.id : Module.End ℂ V)
  H.comp ((flagControlled a S).comp H)

theorem extractNativeCheck_on_eigenstate (a : κ) (S : Module.End ℂ V) (r : Bits κ) (b : Bit) (v : V)
    (hv : S v = binaryPhaseScalar b • v) :
    extractNativeCheck a S (ket κ r ⊗ₜ[ℂ] v) = ket κ (flagReadoutWord a b r) ⊗ₜ[ℂ] v := by
  have hb : r a = 0 ∨ r a = 1 := Classical.em (r a = 0) |>.imp_right zmod_two_eq_one_of_ne_zero
  have hs : b = 0 ∨ b = 1 := Classical.em (b = 0) |>.imp_right zmod_two_eq_one_of_ne_zero
  have ht : flipFlag a r a = if r a = 0 then 1 else 0 := by
    rw [flipFlag_here]
    by_cases h : r a = 0
    · simp [h]
    · rw [if_neg h, zmod_two_eq_one_of_ne_zero h, bit_add_self]
  rcases hb with hr | hr <;> rcases hs with rfl | rfl
  all_goals
    simp only [extractNativeCheck, LinearMap.comp_apply, flagHadamard_on_tmul, map_smul,
      map_add, flagControlled_on_tmul, hr, ht, eq_self, one_ne_zero, if_true, if_false, hv,
      TensorProduct.tmul_smul, flipFlag_twice, binaryPhaseScalar_zero, binaryPhaseScalar_one,
      flagReadoutWord, one_smul]
    simp only [smul_add, smul_smul, flagScale_sq, mul_one, neg_one_mul, mul_neg]
    module

/-- Compose the check extractions in the indicated order. -/
def extractNativeChecks (S : κ → Module.End ℂ V) : List κ → Module.End ℂ (Qubit.QubitRegister κ ⊗[ℂ] V)
  | [] => LinearMap.id
  | a :: tail => (extractNativeChecks S tail).comp (extractNativeCheck a (S a))

private theorem extractNativeChecks_on_eigenstate (S : κ → Module.End ℂ V) (order : List κ) (r s : Bits κ)
    (v : V) (hv : ∀ a, S a v = binaryPhaseScalar (s a) • v) :
    extractNativeChecks S order (ket κ r ⊗ₜ[ℂ] v) =
      ket κ (order.foldl (fun w a => flagReadoutWord a (s a) w) r) ⊗ₜ[ℂ] v := by
  induction order generalizing r with
  | nil => rfl
  | cons a tail ih =>
    rw [extractNativeChecks, LinearMap.comp_apply, extractNativeCheck_on_eigenstate _ _ _ _ _ (hv a),
      ih, List.foldl_cons]

private theorem foldl_flagReadoutWord (order : List κ) (hd : order.Nodup) (r s : Bits κ) (k : κ) :
    (order.foldl (fun w a => flagReadoutWord a (s a) w) r) k = r k + if k ∈ order then s k else 0 := by
  induction order generalizing r with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    rw [List.foldl_cons, ih ht, flagReadoutWord_apply]
    by_cases h : k = a
    · subst k
      simp [ha]
    · simp [h]

/-- Every supplied flag is coherently restored to zero when its input bit
already equals the corresponding check eigenvalue bit. -/
theorem extractNativeChecks_erase (S : κ → Module.End ℂ V) (order : List κ)
    (hn : order.Nodup) (hall : ∀ a, a ∈ order) (s : Bits κ) (v : V)
    (hv : ∀ a, S a v = binaryPhaseScalar (s a) • v) :
    extractNativeChecks S order (ket κ s ⊗ₜ[ℂ] v) = ket κ 0 ⊗ₜ[ℂ] v := by
  rw [extractNativeChecks_on_eigenstate _ _ _ _ _ hv]
  congr 2
  funext k
  rw [foldl_flagReadoutWord _ hn, if_pos (hall k), bit_add_self]
  rfl

end

end QLDPCEncoding
