import QLDPCEncoding.CSS
import Mathlib.Tactic.FieldSimp

/-!
# The initialized coordinate registers

The initialization isometry places the logical word on the free sites,
puts zero on the Z sites, and forms the normalized uniform superposition
of words on the X sites.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev FreeSites (S T : Set ι) := {i : ι // i ∉ S ∪ T}

local instance (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _
local instance (S : Set ι) : Fintype (supportedOn S) := Fintype.ofFinite _

def padLogical (S T : Set ι) (input : Bits (FreeSites S T)) : Bits ι := by
  classical
  exact fun i => if h : i ∉ S ∪ T then input ⟨i, h⟩ else 0

private def amplitude (S : Set ι) : ℂ :=
  (((Real.sqrt (Fintype.card (supportedOn S) : ℝ))⁻¹ : ℝ) : ℂ)

def initializedKet (S T : Set ι) (input : Bits (FreeSites S T)) : Qubit.QubitRegister ι :=
  amplitude S • ∑ u : supportedOn S, ket ι (padLogical S T input + u.val)

private theorem labeledKet_eq_iff (S T : Set ι) (x y : Bits (FreeSites S T))
    (u v : supportedOn S) :
    padLogical S T x + u.val = padLogical S T y + v.val ↔ x = y ∧ u = v := by
  constructor
  · intro h
    have hxy : x = y := by
      funext i
      have hn : i.val ∉ S := fun hi => i.prop (Or.inl hi)
      have he := congrFun h i.val
      simpa [padLogical, i.prop, u.property i.val hn, v.property i.val hn] using he
    subst y
    exact ⟨rfl, Subtype.ext (add_left_cancel h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem amplitude_norm (S : Set ι) :
    star (amplitude S) * (amplitude S * Fintype.card (supportedOn S)) = 1 := by
  have hc : 0 < Fintype.card (supportedOn S) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hroot := (Real.sqrt_pos.2 (by exact_mod_cast hc : 0 < (Fintype.card (supportedOn S) : ℝ))).ne'
  have h := Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card (supportedOn S) : ℝ))
  have hnorm : (Real.sqrt (Fintype.card (supportedOn S) : ℝ))⁻¹ *
      ((Real.sqrt (Fintype.card (supportedOn S) : ℝ))⁻¹ *
        (Fintype.card (supportedOn S) : ℝ)) = 1 := by
    field_simp [hroot]
    nlinarith only [h]
  simp only [amplitude, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hnorm

theorem orthonormal_initializedKet (S T : Set ι) :
    Orthonormal ℂ (initializedKet S T) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  have hs :
      inner ℂ (∑ u : supportedOn S, ket ι (padLogical S T x + u.val))
        (∑ v : supportedOn S, ket ι (padLogical S T y + v.val)) =
          ∑ u : supportedOn S, ∑ v : supportedOn S, if x = y ∧ u = v then 1 else 0 := by
    let b := EuclideanSpace.basisFun (Bits ι) ℂ
    change inner ℂ (∑ u : supportedOn S, b (padLogical S T x + u.val))
      (∑ v : supportedOn S, b (padLogical S T y + v.val)) = _
    rw [sum_inner]
    simp_rw [inner_sum, OrthonormalBasis.inner_eq_ite, labeledKet_eq_iff]
  simp only [initializedKet, inner_smul_left, inner_smul_right, hs]
  by_cases h : x = y
  · simpa [h, mul_left_comm, mul_comm, mul_assoc] using amplitude_norm S
  · simp [h]

theorem initializedKet_x (S T : Set ι) (x : Bits (FreeSites S T))
    (a : Bits ι) (ha : a ∈ supportedOn S) :
    toQubitOperator (cssXCheck a) (initializedKet S T x) = initializedKet S T x := by
  simp only [initializedKet, map_smul, map_sum]
  congr 1
  simp_rw [cssXCheck_apply_basis, add_assoc]
  exact Equiv.sum_comp (Equiv.addRight (⟨a, ha⟩ : supportedOn S))
    (fun (u : supportedOn S) => ket ι (padLogical S T x + u.val))

theorem initializedKet_z (S T : Set ι) (h : Disjoint S T) (x : Bits (FreeSites S T))
    (a : Bits ι) (ha : a ∈ supportedOn T) :
    toQubitOperator (cssZCheck a) (initializedKet S T x) = initializedKet S T x := by
  simp only [initializedKet, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have hp : wordPairing a (padLogical S T x + u.val) = 0 := by
    rw [wordPairing_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ T
    · have hs : i ∉ S := fun hs => Set.disjoint_left.mp h hs hi
      have hu := u.property i hs
      have hx : padLogical S T x i = 0 := by simp [padLogical, show i ∈ S ∪ T from Or.inr hi]
      simp [Pi.add_apply, hx, hu]
    · rw [ha i hi, zero_mul]
  rw [cssZCheck_apply_basis, hp, binaryPhaseScalar_zero, one_smul]

private def prepareLinear (S T : Set ι) :
    EuclideanSpace ℂ (Bits (FreeSites S T)) →ₗ[ℂ] EuclideanSpace ℂ (Bits ι) :=
  (EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ).toBasis.constr ℂ (initializedKet S T)

private theorem prepareLinear_ket (S T : Set ι) (x : Bits (FreeSites S T)) :
    prepareLinear S T (ket (FreeSites S T) x) = initializedKet S T x :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ).toBasis ℂ _ _

/-- Prepare the X and Z sites while retaining every logical amplitude. -/
def prepareCoordinates (S T : Set ι) :
    Qubit.QubitRegister (FreeSites S T) →ₗᵢ[ℂ] Qubit.QubitRegister ι := by
  let b := EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ
  have hfun : (prepareLinear S T) ∘ b.toBasis = initializedKet S T :=
    funext (prepareLinear_ket S T)
  exact (prepareLinear S T).isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (hfun.symm ▸ orthonormal_initializedKet S T)

@[simp] theorem prepareCoordinates_apply_ket (S T : Set ι) (x : Bits (FreeSites S T)) :
    prepareCoordinates S T (ket (FreeSites S T) x) = initializedKet S T x :=
  prepareLinear_ket S T x

theorem prepareCoordinates_fixed (S T : Set ι) (h : Disjoint S T)
    (ψ : Qubit.QubitRegister (FreeSites S T)) :
    (∀ x ∈ supportedOn S, toQubitOperator (cssXCheck x) (prepareCoordinates S T ψ) =
        prepareCoordinates S T ψ) ∧
    (∀ z ∈ supportedOn T, toQubitOperator (cssZCheck z) (prepareCoordinates S T ψ) =
        prepareCoordinates S T ψ) := by
  let b := (EuclideanSpace.basisFun (Bits (FreeSites S T)) ℂ).toBasis
  let f := (prepareCoordinates S T).toLinearMap
  constructor
  · intro x hx
    have he : (toQubitOperator (cssXCheck x)).comp f = f := by
      apply b.ext
      intro w
      change toQubitOperator (cssXCheck x) (prepareCoordinates S T (ket (FreeSites S T) w)) =
        prepareCoordinates S T (ket (FreeSites S T) w)
      rw [prepareCoordinates_apply_ket]
      exact initializedKet_x S T w x hx
    exact DFunLike.congr_fun he ψ
  · intro z hz
    have he : (toQubitOperator (cssZCheck z)).comp f = f := by
      apply b.ext
      intro w
      change toQubitOperator (cssZCheck z) (prepareCoordinates S T (ket (FreeSites S T) w)) =
        prepareCoordinates S T (ket (FreeSites S T) w)
      rw [prepareCoordinates_apply_ket]
      exact initializedKet_z S T h w z hz
    exact DFunLike.congr_fun he ψ

/-- Restrict to the selected sites, with zero extension as the inverse. -/
def supportedOnEquiv (S : Set ι) : supportedOn S ≃ₗ[Bit] Bits S := by
  classical
  exact {
    toFun := fun w i => w.val i.val
    invFun := fun w => ⟨fun i => if h : i ∈ S then w ⟨i, h⟩ else 0,
      fun i hi => dif_neg hi⟩
    left_inv := by
      intro w
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, w.prop i hi]
    right_inv := by
      intro w
      funext i
      exact dif_pos i.prop
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem finrank_supportedOn (S : Set ι) :
    Module.finrank Bit (supportedOn S) = Nat.card S := by
  classical
  let _ : Fintype S := Fintype.ofFinite _
  rw [(supportedOnEquiv S).finrank_eq]
  simpa only [Length, Nat.card_eq_fintype_card] using (finrank_word_eq_length (F := Bit) (ι := S))

private theorem card_partition (S T : Set ι) (h : Disjoint S T) :
    Fintype.card ι = Nat.card S + Nat.card T + Nat.card (FreeSites S T) := by
  classical
  let e : (S ⊕ T) ⊕ FreeSites S T ≃ ι :=
    (((Equiv.Set.union h).symm).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (S ∪ T))
  have he := (Nat.card_congr e).symm
  rwa [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card (α := ι)] at he

/-- The range of the initializer is the entire signed coordinate CSS code. -/
theorem prepareCoordinates_range (S T : Set ι) (h : Disjoint S T) :
    LinearMap.range (prepareCoordinates S T).toLinearMap =
      (binaryCSSQuantumCodeOfDualLe ⟨supportedOn S⟩ ⟨supportedOn T⟩
        (supported_checks_dual_le h)).carrier := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨ψ, rfl⟩
    exact (mem_css_iff _ _ _ _).2 (prepareCoordinates_fixed S T h ψ)
  · rw [LinearMap.finrank_range_of_inj (prepareCoordinates S T).injective,
      Qubit.finrank_qubitRegister, binaryCSSQuantumCodeOfDualLe_finrank_carrier]
    suffices he : Fintype.card (FreeSites S T) =
        Fintype.card ι - Nat.card S - Nat.card T by
      simp only [Length, Dimension, finrank_supportedOn, he, le_refl]
    have hc := card_partition S T h
    rw [Nat.card_eq_fintype_card (α := FreeSites S T)] at hc
    omega

end

end QLDPCEncoding
