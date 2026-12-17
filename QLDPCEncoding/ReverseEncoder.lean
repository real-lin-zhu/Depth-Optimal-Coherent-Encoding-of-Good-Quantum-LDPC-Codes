import QLDPCEncoding.HadamardInitialization
import QLDPCEncoding.InPlaceAddition

namespace QLDPCEncoding
open QEC.Semantics QEC.Distillation.OneQubitMagic
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hadamardTwice (S : Set ι) (ψ : Qubit.QubitRegister ι) :
    hadamardLayer S (hadamardLayer S ψ) = ψ := by
  classical
  have hh : hadamardMatrix * hadamardMatrix = 1 := by
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul_same,Matrix.toLpLin_one]
    exact hadamardOperator_square
  let T : ι → Matrix Bit Bit ℂ := fun i => Matrix.of fun y x =>
    if i ∈ S then hadamardMatrix y x else if y = x then 1 else 0
  have ht (i : ι) : T i*T i = 1 := by
    by_cases hi : i ∈ S
    · have h : T i = hadamardMatrix := by ext a b; simp [T,hi]
      rw [h]
      exact hh
    · have h : T i = 1 := by ext a b; simp [T,hi,Matrix.one_apply]
      rw [h,one_mul]
  let M : Matrix (Bits ι) (Bits ι) ℂ := Matrix.of fun y x => ∏ i, T i (y i) (x i)
  have hm : M*M = 1 := by
    ext y x
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [M,Matrix.of_apply,← Finset.prod_mul_distrib]
    let f := fun (i : ι) (b : Bit) => T i (y i) b * T i b (x i)
    change (∑ z : Bits ι, ∏ i, f i (z i)) = _
    rw [← Fintype.prod_sum]
    have h (i : ι) : (∑ b, f i b) = if y i = x i then 1 else 0 := by
      change (T i*T i) (y i) (x i) = _
      rw [ht,Matrix.one_apply]
    simp_rw [h]
    split
    · subst x; simp
    · rename_i hne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  change ((Matrix.toLpLin 2 2 M).comp (Matrix.toLpLin 2 2 M)) ψ = ψ
  rw [← Matrix.toLpLin_mul_same,hm,Matrix.toLpLin_one]
  rfl

local instance logicalSites (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

/-- Reverse the same schedule and finish with the Hadamards on the
original sites. The result has the original logical input and zero padding. -/
theorem reverseEncoder (S T : Set ι) (L : List (List (CNOT ι))) (hv : CNOT.ValidLayers L) :
    let R := CNOT.reverseLayers L
    CNOT.ValidLayers R ∧ R.flatten.length = L.flatten.length ∧ R.length = L.length ∧
      ∀ ψ : Qubit.QubitRegister (FreeSites S T),
        hadamardLayer S (coherent (CNOT.runPermutation R.flatten)
          (coherent (CNOT.runPermutation L.flatten) (prepareCoordinates S T ψ))) =
          zeroPadCoordinates S T ψ := by
  intro R
  refine ⟨CNOT.reverseLayers_valid hv,by simp [R,CNOT.flatten_reverseLayers],
    by simp [R,CNOT.reverseLayers],?_⟩
  have hinv (φ : Qubit.QubitRegister ι) :
      coherent (CNOT.runPermutation R.flatten) (coherent (CNOT.runPermutation L.flatten) φ) = φ := by
    suffices h : (coherent (CNOT.runPermutation R.flatten)).toLinearEquiv.toLinearMap.comp
        (coherent (CNOT.runPermutation L.flatten)).toLinearEquiv.toLinearMap = LinearMap.id from
      LinearMap.congr_fun h φ
    apply (EuclideanSpace.basisFun (Bits ι) ℂ).toBasis.ext
    intro x
    change coherent (CNOT.runPermutation R.flatten)
      (coherent (CNOT.runPermutation L.flatten) (ket ι x)) = ket ι x
    rw [coherent_apply_ket,coherent_apply_ket]
    unfold R
    rw [CNOT.flatten_reverseLayers]
    exact congrArg (ket ι) (CNOT.run_reverse_run _ _)
  intro ψ
  rw [hinv]
  change hadamardLayer S ((prepareCoordinates S T).toLinearMap ψ) = _
  rw [prepareCoordinates_eq_hadamardLayer,LinearMap.comp_apply,hadamardTwice]

end
end QLDPCEncoding
