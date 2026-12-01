import QLDPCEncoding.ControlledCSS
import QLDPCEncoding.InPlaceAddition

/-!
# A layer of controlled Paulis between a computation and its inverse

The source word stays in the flags. The computed target word controls
one X or Z at each data site, and the inverse computation clears it.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxSize 1024

variable {κ ι W : Type} [Fintype κ] [Fintype ι] [Fintype W]
  [DecidableEq κ] [DecidableEq ι] [DecidableEq W]

def purePauliOperator (xType : Bool) (w : Bits ι) : Module.End ℂ (Qubit.QubitRegister ι) :=
  toQubitOperator (if xType then cssXCheck w else cssZCheck w)

private theorem purePauliOperator_zero (xType : Bool) : purePauliOperator (ι := ι) xType 0 = 1 := by
  cases xType <;> simpa [purePauliOperator, binaryOne] using (toQubitOperator_one (ι := ι))

private theorem purePauliOperator_add (xType : Bool) (u v : Bits ι) :
    purePauliOperator xType (u + v) = purePauliOperator xType u * purePauliOperator xType v := by
  cases xType <;> simp [purePauliOperator, ← toQubitOperator_binaryMul]

private def supportControl (p : ι) : AdditionWires κ ι W := Sum.inr (Sum.inl p)

/-- Each pair of wires uses its own stored bit and data site. -/
def computedPauliPairs : List (AdditionWires κ ι W × ι) :=
  (Finset.univ : Finset ι).toList.map fun p => (supportControl p, p)

theorem computedPauliPairs_disjoint :
    (computedPauliPairs (κ := κ) (ι := ι) (W := W)).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  apply List.Pairwise.map
  · intro p q h
    exact ⟨fun e => h (Sum.inl.inj (Sum.inr.inj e)), h⟩
  · exact (Finset.univ : Finset ι).nodup_toList

@[simp] theorem computedPauliPairs_length :
    (computedPauliPairs (κ := κ) (ι := ι) (W := W)).length = Fintype.card ι := by
  simp [computedPauliPairs]

/-- The pairwise disjoint controlled gates, one at each data site. -/
def computedPauliLayer (xType : Bool) :
    Module.End ℂ (Qubit.QubitRegister (AdditionWires κ ι W) ⊗[ℂ] Qubit.QubitRegister ι) :=
  (computedPauliPairs.map fun p => flagControlled p.1 (purePauliOperator xType (Pi.single p.2 1))).prod

private theorem computedPauliLayer_list (xType : Bool) (sites : List ι) (w : Bits (AdditionWires κ ι W))
    (ψ : Qubit.QubitRegister ι) :
    (sites.map fun p => flagControlled (supportControl p) (purePauliOperator xType (Pi.single p 1))).prod
      (ket _ w ⊗ₜ[ℂ] ψ) = ket _ w ⊗ₜ[ℂ]
        purePauliOperator xType ((sites.map fun p => Pi.single p (w (supportControl p))).sum) ψ := by
  induction sites generalizing ψ with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, purePauliOperator_zero, Module.End.one_apply]
  | cons p sites ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, flagControlled_on_tmul, List.sum_cons,
      purePauliOperator_add]
    by_cases h : w (supportControl p) = 0
    · simp only [h, eq_self, if_true, Pi.single_zero, purePauliOperator_zero, Module.End.one_apply]
    · simp only [zmod_two_eq_one_of_ne_zero h, one_ne_zero, if_false]

theorem computedPauliLayer_on_tmul (xType : Bool) (w : Bits (AdditionWires κ ι W)) (ψ : Qubit.QubitRegister ι) :
    computedPauliLayer xType (ket _ w ⊗ₜ[ℂ] ψ) =
      ket _ w ⊗ₜ[ℂ] purePauliOperator xType (w ∘ supportControl) ψ := by
  have hf := computedPauliLayer_list xType (Finset.univ : Finset ι).toList w ψ
  have hw := List.sum_toFinset (fun p : ι => Pi.single p (w (supportControl p))) (Finset.univ : Finset ι).nodup_toList
  rw [Finset.toList_toFinset] at hw
  change (∑ p, Pi.single p ((w ∘ supportControl) p)) = _ at hw
  rw [word_eq_sum_single] at hw
  rw [← hw] at hf
  simpa only [computedPauliLayer, computedPauliPairs, List.map_map, Function.comp_def] using hf

namespace CleanAddition

variable {T : Bits κ →ₗ[Bit] Bits ι} (a : CleanAddition T W)

/-- Compute the support, apply the disjoint controls, and uncompute the support. -/
def applyComputedPauli (xType : Bool) :
    Module.End ℂ (Qubit.QubitRegister (AdditionWires κ ι W) ⊗[ℂ] Qubit.QubitRegister ι) :=
  let U := coherent (CNOT.runPermutation a.layers.flatten)
  let F := TensorProduct.map U.toLinearEquiv.toLinearMap (LinearMap.id : Module.End ℂ (Qubit.QubitRegister ι))
  let B := TensorProduct.map U.symm.toLinearEquiv.toLinearMap (LinearMap.id : Module.End ℂ (Qubit.QubitRegister ι))
  B.comp ((computedPauliLayer xType).comp F)

theorem applyComputedPauli_on_clean (xType : Bool) (s : Bits κ) (ψ : Qubit.QubitRegister ι) :
    a.applyComputedPauli xType (ket _ (additionWord s (0 : Bits ι) (0 : Bits W)) ⊗ₜ[ℂ] ψ) =
      ket _ (additionWord s (0 : Bits ι) (0 : Bits W)) ⊗ₜ[ℂ] purePauliOperator xType (T s) ψ := by
  let U := coherent (CNOT.runPermutation a.layers.flatten)
  let w := additionWord s (0 : Bits ι) (0 : Bits W)
  let w' := additionWord s (T s) (0 : Bits W)
  have hcompute : U (ket _ w) = ket _ w' := by
    rw [show U (ket _ w) = ket _ (CNOT.run a.layers.flatten w) from coherent_apply_ket _ _]
    dsimp only [w, w']
    rw [a.run, zero_add]
  have hclear : U.symm (ket _ w') = ket _ w := by rw [← hcompute, U.symm_apply_apply]
  have hword : w' ∘ supportControl = T s := rfl
  simp only [applyComputedPauli, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  change (TensorProduct.map U.symm.toLinearEquiv.toLinearMap LinearMap.id)
    (computedPauliLayer xType (U (ket _ w) ⊗ₜ[ℂ] ψ)) = _
  rw [hcompute, computedPauliLayer_on_tmul, hword, TensorProduct.map_tmul]
  change U.symm (ket _ w') ⊗ₜ[ℂ] purePauliOperator xType (T s) ψ = _
  rw [hclear]

/-- Count the two CNOT schedules and the single layer of pairwise controls. -/
theorem applyComputedPauli_gateDepth :
    a.layers.flatten.length + (computedPauliPairs (κ := κ) (ι := ι) (W := W)).length +
        (CNOT.reverseLayers a.layers).flatten.length = 2 * a.layers.flatten.length + Fintype.card ι ∧
      a.layers.length + 1 + (CNOT.reverseLayers a.layers).length = 2 * a.layers.length + 1 := by
  constructor
  · rw [computedPauliPairs_length, CNOT.flatten_reverseLayers, List.length_reverse]
    omega
  · simp only [CNOT.reverseLayers, List.length_map, List.length_reverse]
    omega

end CleanAddition

end

end QLDPCEncoding
