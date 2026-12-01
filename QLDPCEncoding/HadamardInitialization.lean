import QLDPCEncoding.Initialization
import QEC.Distillation.Universality.OneQubitClifford

/-!
# Hadamard initialization on the code block

Start with the logical input on its designated wires and zero on every
other wire. Applying one layer of Hadamards to the X rectangle gives the
coordinate initialization isometry of the encoder.
-/

namespace QLDPCEncoding

open QEC.Semantics QEC.Distillation.OneQubitMagic

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _
local instance (S : Set ι) : Fintype (supportedOn S) := Fintype.ofFinite _
local instance (S : Set ι) : Fintype S := Fintype.ofFinite _

private def hadamardLayerMatrix (S : Set ι) : Matrix (Bits ι) (Bits ι) ℂ := by
  classical
  exact Matrix.of fun y x => ∏ i : ι,
    if i ∈ S then hadamardMatrix (y i) (x i) else if y i = x i then 1 else 0

/-- The tensor product of the one-qubit Hadamard gates at the selected
physical sites and identity operators on every other wire. -/
def hadamardLayer (S : Set ι) : Module.End ℂ (Qubit.QubitRegister ι) :=
  Matrix.toLpLin 2 2 (hadamardLayerMatrix S)

/-- Place the input on the free sites, with all other qubits in zero. -/
def zeroPadCoordinates (S T : Set ι) :
    Qubit.QubitRegister (FreeSites S T) →ₗ[ℂ] Qubit.QubitRegister ι :=
  (EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ).toBasis.constr ℂ
    (fun x => ket ι (padLogical S T x))

@[simp] theorem zeroPadCoordinates_apply_ket (S T : Set ι) (x : Bits (FreeSites S T)) :
    zeroPadCoordinates S T (ket (FreeSites S T) x) = ket ι (padLogical S T x) :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ).toBasis ℂ _ _

private theorem hadamardLayer_coeff (S : Set ι) (x y : Bits ι) :
    (hadamardLayer S (ket ι x)) y = hadamardLayerMatrix S y x := by
  have hb : (EuclideanSpace.basisFun (Bits ι) ℂ x).ofLp = Pi.single x 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change ((hadamardLayerMatrix S).mulVec (EuclideanSpace.basisFun (Bits ι) ℂ x).ofLp) y = _
  rw [hb]
  rw [Matrix.mulVec_single_one]
  rfl

private theorem hadamard_zero_column (b : Bit) :
    hadamardMatrix b 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hb : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases hb b with rfl | rfl <;> rfl

private theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem hadamardLayer_padded_ket (S T : Set ι) (x : Bits (FreeSites S T)) :
    hadamardLayer S (ket ι (padLogical S T x)) = initializedKet S T x := by
  classical
  let z := padLogical S T x
  let β : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let α : ℂ := (((Real.sqrt (Fintype.card (supportedOn S) : ℝ))⁻¹ : ℝ) : ℂ)
  have hz (i : ι) (hi : i ∈ S) : z i = 0 := by
    simp [z, padLogical, show i ∈ S ∪ T from Or.inl hi]
  have hc : Fintype.card (supportedOn S) = 2 ^ S.toFinset.card := by
    rw [Fintype.card_congr (supportedOnEquiv S).toEquiv, Fintype.card_fun, Set.toFinset_card] <;> rfl
  have hα : β ^ S.toFinset.card = α := by
    dsimp only [β, α]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, sqrt_two_pow, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  let w : EuclideanSpace ℂ (Bits ι) := hadamardLayer S (ket ι z)
  let v : EuclideanSpace ℂ (Bits ι) := initializedKet S T x
  suffices h : w = v from h
  apply PiLp.ext
  intro y
  have heval : inner ℂ (EuclideanSpace.basisFun (Bits ι) ℂ y) v = v y := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  calc
    _ = hadamardLayerMatrix S y z := hadamardLayer_coeff S z y
    _ = inner ℂ (EuclideanSpace.basisFun (Bits ι) ℂ y) v := ?_
    _ = _ := heval
  have hv : v = α • ∑ u : supportedOn S, EuclideanSpace.basisFun (Bits ι) ℂ (z + u.val) := rfl
  rw [hv]
  simp only [hadamardLayerMatrix, Matrix.of_apply, inner_smul_right, inner_sum, OrthonormalBasis.inner_eq_ite]
  by_cases h : ∀ i : ι, i ∉ S → y i = z i
  · let u : supportedOn S := ⟨y - z, fun i hi => sub_eq_zero.mpr (h i hi)⟩
    have hu : z + u.val = y := by
      change z + (y - z) = y
      abel
    have huniq (v : supportedOn S) : y = z + v.val ↔ v = u := by
      constructor
      · intro hv
        exact Subtype.ext (add_left_cancel (hv.symm.trans hu.symm))
      · rintro rfl
        exact hu.symm
    have hsites : (Finset.univ.filter fun i : ι => i ∈ S) = S.toFinset := by
      ext i
      simp
    simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
    calc
      _ = ∏ i : ι, if i ∈ S then β else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp only [if_pos hi, hz i hi]
          exact hadamard_zero_column (y i)
        · simp [hi, h i hi]
      _ = β ^ S.toFinset.card := by rw [← Finset.prod_filter, hsites, Finset.prod_const]
      _ = α := hα
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hn (u : supportedOn S) : y ≠ z + u.val := by
      intro hu
      exact hne (by simpa [Pi.add_apply, u.prop i hi] using congrFun hu i)
    simp only [hn, if_false, Finset.sum_const_zero, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, hne]

/-- A single layer of individual Hadamards exactly prepares the X sites
while the already zero Z sites and the logical inputs are retained. -/
theorem prepareCoordinates_eq_hadamardLayer (S T : Set ι) :
    (prepareCoordinates S T).toLinearMap = (hadamardLayer S).comp (zeroPadCoordinates S T) := by
  apply (EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ).toBasis.ext
  intro x
  change prepareCoordinates S T (ket (FreeSites S T) x) =
    hadamardLayer S (zeroPadCoordinates S T (ket (FreeSites S T) x))
  rw [prepareCoordinates_apply_ket, zeroPadCoordinates_apply_ket, hadamardLayer_padded_ket]

end

end QLDPCEncoding
