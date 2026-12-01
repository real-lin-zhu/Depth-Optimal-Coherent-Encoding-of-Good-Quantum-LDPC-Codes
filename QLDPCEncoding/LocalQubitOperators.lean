import QEC.Semantics.Core.SubsystemOperatorAlgebra

/-!
# Matrix entries of tensor-local qubit operators

Lean-QECert's subsystem support is equivalent to two computational
basis properties. Outside labels must agree, and their common value
does not affect the local matrix entry.
-/

namespace QLDPCEncoding

open QEC.Semantics
open scoped TensorProduct

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "Reg" => Qubit.QubitRegister I
local notation "ket" => EuclideanSpace.basisFun (Qubit.Bitstring I) ℂ

def qubitEntry (A : Operator Reg) (x y : Qubit.Bitstring I) : ℂ :=
  inner ℂ (ket x) (A (ket y))

theorem qubitEntry_ext {A B : Operator Reg} (h : ∀ x y, qubitEntry A x y = qubitEntry B x y) : A = B := by
  apply (ket).toBasis.ext
  intro y
  change A (ket y) = B (ket y)
  apply (ext_iff_inner_left ℂ).mpr
  intro v
  have he (x) : inner ℂ (ket x) (A (ket y)) = inner ℂ (ket x) (B (ket y)) := h x y
  rw [← (ket).sum_repr' v]
  simp only [sum_inner, inner_smul_left, he]

theorem qubitEntry_mul (A B : Operator Reg) (x y : Qubit.Bitstring I) :
    qubitEntry (A * B) x y = ∑ z, qubitEntry A x z * qubitEntry B z y := by
  unfold qubitEntry
  conv_lhs => rw [Module.End.mul_apply, ← (ket).sum_repr' (B (ket y))]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]

theorem qubitEntry_adjoint (A : Operator Reg) (x y : Qubit.Bitstring I) :
    qubitEntry (LinearMap.adjoint A) x y = (starRingEnd ℂ) (qubitEntry A y x) := by
  unfold qubitEntry
  rw [LinearMap.adjoint_inner_right, inner_conj_symm]

private theorem localExtension_entry (S : FiniteSubsystem I) (A : Operator S.selectedSystem)
    (x y : Qubit.Bitstring I) :
    qubitEntry (S.extendLocalToRegister A) x y =
      qubitEntry A (S.splitBitstring x).1 (S.splitBitstring y).1 *
        inner ℂ (EuclideanSpace.basisFun (Qubit.Bitstring S.ComplementCoordinates) ℂ (S.splitBitstring x).2)
          (EuclideanSpace.basisFun (Qubit.Bitstring S.ComplementCoordinates) ℂ (S.splitBitstring y).2) := by
  unfold qubitEntry
  rw [← inner_conj_symm, FiniteSubsystem.extendLocalToRegister, UnitaryTransport.inner_conjOperator]
  simp only [UnitaryTransport.symm_toLinearEquiv, LinearEquiv.symm_symm]
  rw [S.registerFactorization_apply_basis, S.registerFactorization_apply_basis]
  simp only [FiniteSubsystem.extendLocal, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.inner_tmul,
    map_mul, inner_conj_symm]

theorem qubitSupported_entry_zero (S : FiniteSubsystem I) {A : Operator Reg} (hA : S.OperatorSupportedOnRegister A)
    (x y : Qubit.Bitstring I) (h : ∃ i ∉ S.selected, x i ≠ y i) : qubitEntry A x y = 0 := by
  classical
  obtain ⟨A₁, rfl⟩ := hA
  obtain ⟨i, hi, hxy⟩ := h
  have hlabels : (S.splitBitstring x).2 ≠ (S.splitBitstring y).2 := fun h => hxy (congrFun h ⟨i, hi⟩)
  rw [localExtension_entry, (EuclideanSpace.basisFun (Qubit.Bitstring S.ComplementCoordinates) ℂ).inner_eq_zero hlabels, mul_zero]

theorem qubitSupported_entry_eq (S : FiniteSubsystem I) {A : Operator Reg} (hA : S.OperatorSupportedOnRegister A)
    (x y u v : Qubit.Bitstring I)
    (hxy : ∀ i ∉ S.selected, x i = y i) (huv : ∀ i ∉ S.selected, u i = v i)
    (hxu : ∀ i ∈ S.selected, x i = u i) (hyv : ∀ i ∈ S.selected, y i = v i) :
    qubitEntry A x y = qubitEntry A u v := by
  obtain ⟨A₁, rfl⟩ := hA
  have hxy' : (S.splitBitstring x).2 = (S.splitBitstring y).2 := funext fun i => hxy i i.property
  have huv' : (S.splitBitstring u).2 = (S.splitBitstring v).2 := funext fun i => huv i i.property
  have hxu' : (S.splitBitstring x).1 = (S.splitBitstring u).1 := funext fun i => hxu i i.property
  have hyv' : (S.splitBitstring y).1 = (S.splitBitstring v).1 := funext fun i => hyv i i.property
  rw [localExtension_entry, localExtension_entry, hxy', huv', hxu', hyv']
  simp

theorem qubitSupported_of_entries (S : FiniteSubsystem I) {A : Operator Reg}
    (hzero : ∀ x y : Qubit.Bitstring I, (∃ i ∉ S.selected, x i ≠ y i) → qubitEntry A x y = 0)
    (heq : ∀ x y u v : Qubit.Bitstring I,
      (∀ i ∉ S.selected, x i = y i) → (∀ i ∉ S.selected, u i = v i) →
      (∀ i ∈ S.selected, x i = u i) → (∀ i ∈ S.selected, y i = v i) →
        qubitEntry A x y = qubitEntry A u v) :
    S.OperatorSupportedOnRegister A := by
  classical
  let pad (x : Qubit.Bitstring S.SelectedCoordinates) := S.recombineBitstring (x, fun _ => 0)
  let b := EuclideanSpace.basisFun (Qubit.Bitstring S.SelectedCoordinates) ℂ
  let C : Operator S.selectedSystem := b.toBasis.constr ℂ fun y => ∑ x, qubitEntry A (pad x) (pad y) • b x
  have hC (x y : Qubit.Bitstring S.SelectedCoordinates) : qubitEntry C x y = qubitEntry A (pad x) (pad y) := by
    unfold qubitEntry
    change inner ℂ (b x) (C (b y)) = _
    rw [show C (b y) = ∑ j, qubitEntry A (pad j) (pad y) • b j from Module.Basis.constr_basis b.toBasis ℂ _ y]
    simp only [inner_sum, inner_smul_right, OrthonormalBasis.inner_eq_ite]
    rw [Finset.sum_eq_single x]
    · simp only [if_true, eq_self_iff_true, mul_one, qubitEntry]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  refine ⟨C, qubitEntry_ext fun x y => ?_⟩
  by_cases hxy : ∃ i ∉ S.selected, x i ≠ y i
  · rw [qubitSupported_entry_zero S ⟨C, rfl⟩ x y hxy, hzero x y hxy]
  · push Not at hxy
    have hlabels : (S.splitBitstring x).2 = (S.splitBitstring y).2 := funext fun i => hxy i i.property
    rw [localExtension_entry, hlabels, OrthonormalBasis.inner_eq_one, mul_one, hC]
    symm
    apply heq x y (pad (S.splitBitstring x).1) (pad (S.splitBitstring y).1) hxy
    · intro i hi
      simp [pad, FiniteSubsystem.recombineBitstring, hi]
    · intro i hi
      simp [pad, FiniteSubsystem.recombineBitstring, FiniteSubsystem.splitBitstring, hi]
    · intro i hi
      simp [pad, FiniteSubsystem.recombineBitstring, FiniteSubsystem.splitBitstring, hi]

/-- Enlarging the allowed site set preserves physical tensor support. -/
theorem qubitSupported_mono (S T : FiniteSubsystem I) (hst : S.selected ⊆ T.selected)
    {A : Operator Reg} (hA : S.OperatorSupportedOnRegister A) : T.OperatorSupportedOnRegister A := by
  apply qubitSupported_of_entries T
  · rintro x y ⟨i, hi, hxy⟩
    exact qubitSupported_entry_zero S hA x y ⟨i, fun hs => hi (hst hs), hxy⟩
  · intro x y u v hxy huv hxu hyv
    by_cases hbad : ∃ i ∉ S.selected, x i ≠ y i
    · obtain ⟨i, hi, hne⟩ := hbad
      have ht : i ∈ T.selected := by by_contra h; exact hne (hxy _ h)
      have hne' : u i ≠ v i := fun h => hne ((hxu _ ht).trans (h.trans (hyv _ ht).symm))
      rw [qubitSupported_entry_zero S hA x y ⟨i, hi, hne⟩, qubitSupported_entry_zero S hA u v ⟨i, hi, hne'⟩]
    · push Not at hbad
      apply qubitSupported_entry_eq S hA x y u v hbad
      · intro i hi
        by_cases ht : i ∈ T.selected
        · exact (hxu _ ht).symm.trans ((hbad _ hi).trans (hyv _ ht))
        · exact huv _ ht
      · intro i hi
        exact hxu _ (hst hi)
      · intro i hi
        exact hyv _ (hst hi)

theorem qubitSupported_adjoint (S : FiniteSubsystem I) {A : Operator Reg} (hA : S.OperatorSupportedOnRegister A) :
    S.OperatorSupportedOnRegister (LinearMap.adjoint A) := by
  apply qubitSupported_of_entries S
  · rintro x y ⟨i, hi, hxy⟩
    rw [qubitEntry_adjoint, qubitSupported_entry_zero S hA y x ⟨i, hi, Ne.symm hxy⟩, map_zero]
  · intro x y u v hxy huv hxu hyv
    rw [qubitEntry_adjoint, qubitEntry_adjoint,
      qubitSupported_entry_eq S hA y x v u (fun i hi => (hxy i hi).symm) (fun i hi => (huv i hi).symm) hyv hxu]

private def overwriteQubitLabel (s : Finset I) (x y : Qubit.Bitstring I) : Qubit.Bitstring I :=
  fun i => if i ∈ s then y i else x i

private theorem qubitEntry_mul_of_disjoint (S T : FiniteSubsystem I)
    (hST : Disjoint S.selected T.selected) {A B : Operator Reg}
    (hA : S.OperatorSupportedOnRegister A) (hB : T.OperatorSupportedOnRegister B) (x y : Qubit.Bitstring I) :
    qubitEntry (A * B) x y =
      qubitEntry A x (overwriteQubitLabel S.selected x y) * qubitEntry B (overwriteQubitLabel S.selected x y) y := by
  classical
  rw [qubitEntry_mul, Finset.sum_eq_single (overwriteQubitLabel S.selected x y)]
  · intro z _ hz
    by_cases hxy : ∃ i ∉ S.selected, x i ≠ z i
    · rw [qubitSupported_entry_zero S hA x z hxy, zero_mul]
    · push Not at hxy
      by_cases hzy : ∃ i ∉ T.selected, z i ≠ y i
      · rw [qubitSupported_entry_zero T hB z y hzy, mul_zero]
      · push Not at hzy
        exfalso
        apply hz
        funext i
        by_cases hi : i ∈ S.selected
        · simpa only [overwriteQubitLabel, if_pos hi] using hzy i
            (fun ht => (Finset.disjoint_left.mp hST) hi ht)
        · simpa only [overwriteQubitLabel, if_neg hi] using (hxy i hi).symm
  · simp

/-- Concrete tensor-local operators with disjoint qubit supports commute. -/
theorem qubitSupported_commute_of_disjoint (S T : FiniteSubsystem I) (hST : Disjoint S.selected T.selected)
    {A B : Operator Reg} (hA : S.OperatorSupportedOnRegister A) (hB : T.OperatorSupportedOnRegister B) :
    Commute A B := by
  classical
  show A * B = B * A
  apply qubitEntry_ext
  intro x y
  let z := overwriteQubitLabel S.selected x y
  let w := overwriteQubitLabel T.selected x y
  rw [qubitEntry_mul_of_disjoint S T hST hA hB, qubitEntry_mul_of_disjoint T S hST.symm hB hA]
  change qubitEntry A x z * qubitEntry B z y = qubitEntry B x w * qubitEntry A w y
  by_cases hxy : ∀ i ∉ S.selected ∪ T.selected, x i = y i
  · have ha : qubitEntry A x z = qubitEntry A w y := by
      apply qubitSupported_entry_eq S hA
      · intro i hi
        simp [z, overwriteQubitLabel, hi]
      · intro i hi
        by_cases ht : i ∈ T.selected
        · simp [w, overwriteQubitLabel, ht]
        · simpa [w, overwriteQubitLabel, ht] using hxy i (by simp [hi, ht])
      · intro i hi
        simp [w, overwriteQubitLabel, show i ∉ T.selected from fun ht => (Finset.disjoint_left.mp hST) hi ht]
      · intro i hi
        simp [z, overwriteQubitLabel, hi]
    have hb : qubitEntry B z y = qubitEntry B x w := by
      apply qubitSupported_entry_eq T hB
      · intro i hi
        by_cases hs : i ∈ S.selected
        · simp [z, overwriteQubitLabel, hs]
        · simpa [z, overwriteQubitLabel, hs] using hxy i (by simp [hi, hs])
      · intro i hi
        simp [w, overwriteQubitLabel, hi]
      · intro i hi
        simp [z, overwriteQubitLabel, show i ∉ S.selected from fun hs => (Finset.disjoint_left.mp hST) hs hi]
      · intro i hi
        simp [w, overwriteQubitLabel, hi]
    rw [ha, hb, mul_comm]
  · push Not at hxy
    obtain ⟨i, hi, hne⟩ := hxy
    have hs : i ∉ S.selected := fun h => hi (Finset.mem_union_left _ h)
    have ht : i ∉ T.selected := fun h => hi (Finset.mem_union_right _ h)
    have hz : z i ≠ y i := by simpa [z, overwriteQubitLabel, hs] using hne
    have hw : w i ≠ y i := by simpa [w, overwriteQubitLabel, ht] using hne
    rw [qubitSupported_entry_zero T hB z y ⟨i, ht, hz⟩, qubitSupported_entry_zero S hA w y ⟨i, hs, hw⟩, mul_zero, mul_zero]

end

end QLDPCEncoding
