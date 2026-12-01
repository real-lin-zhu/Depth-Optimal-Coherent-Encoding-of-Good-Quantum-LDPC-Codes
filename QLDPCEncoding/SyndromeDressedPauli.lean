import QLDPCEncoding.NativeGibbs

/-!
# Logical observables with a syndrome-dependent sign

Multiplying a normalizer Pauli by signs on the literal joint syndrome
projectors preserves its square and the anticommutation of a logical
pair. The sign can depend on only one of the measured sectors.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "Reg" => Qubit.QubitRegister I
local notation "Syn" => Bits (κZ ⊕ κX)
local notation "E" => projector P Q horth
local notation "checks" => binaryCSSParityCheckGenerators P Q

def cssSyndromeSign (phase : Syn → Bit) : Operator Reg :=
  ∑ s, binaryPhaseScalar (phase s) • E s

private theorem projector_mul_cssSyndromeSign (s : Syn) (phase : Syn → Bit) :
    E s * cssSyndromeSign P Q horth phase = binaryPhaseScalar (phase s) • E s := by
  classical
  simp only [cssSyndromeSign, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_eq_single s]
  · rw [projector_square]
  · intro t _ ht
    rw [projector_mul_of_ne P Q horth s t ht.symm, smul_zero]
  · simp

theorem cssSyndromeSign_mul (a b : Syn → Bit) :
    cssSyndromeSign P Q horth a * cssSyndromeSign P Q horth b =
      cssSyndromeSign P Q horth (fun s => a s + b s) := by
  change (∑ s, binaryPhaseScalar (a s) • E s) * cssSyndromeSign P Q horth b =
    ∑ s, binaryPhaseScalar (a s + b s) • E s
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [smul_mul_assoc, projector_mul_cssSyndromeSign, smul_smul, binaryPhaseScalar_add]

theorem cssSyndromeSign_square (phase : Syn → Bit) :
    cssSyndromeSign P Q horth phase * cssSyndromeSign P Q horth phase = 1 := by
  rw [cssSyndromeSign_mul]
  simpa only [cssSyndromeSign, binary_add_self, binaryPhaseScalar_zero, one_smul] using sum_projector P Q horth

theorem cssSyndromeSign_adjoint (phase : Syn → Bit) :
    LinearMap.adjoint (cssSyndromeSign P Q horth phase) = cssSyndromeSign P Q horth phase := by
  simp only [cssSyndromeSign, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  let a := binaryPhaseScalar (phase s)
  have hs : star a = a := by by_cases h : phase s = 0 <;> simp [a, binaryPhaseScalar, h]
  change LinearMap.adjoint (a • E s) = a • E s
  rw [show LinearMap.adjoint (a • E s) = star a • LinearMap.adjoint (E s) from
    map_smulₛₗ (LinearMap.adjoint : Operator Reg ≃ₗ⋆[ℂ] Operator Reg) a (E s), hs, projector_adjoint]

theorem cssSyndromeSign_pauli_commute (p : Binary I) (hp : stabilizerSyndrome checks p = 0)
    (phase : Syn → Bit) :
    Commute (toHermitianQubitOperator p) (cssSyndromeSign P Q horth phase) := by
  show _ * _ = _ * _
  simp only [cssSyndromeSign, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [pauli_mul_projector_add P Q horth, hp, add_zero]

def syndromeDressedPauli (p : Binary I) (phase : Syn → Bit) : Operator Reg :=
  toHermitianQubitOperator p * cssSyndromeSign P Q horth phase

theorem syndromeDressedPauli_adjoint (p : Binary I) (hp : stabilizerSyndrome checks p = 0) (phase : Syn → Bit) :
    LinearMap.adjoint (syndromeDressedPauli P Q horth p phase) = syndromeDressedPauli P Q horth p phase := by
  rw [syndromeDressedPauli, Module.End.mul_eq_comp, LinearMap.adjoint_comp, ← Module.End.mul_eq_comp,
    cssSyndromeSign_adjoint, adjoint_toHermitianQubitOperator_eq_self]
  exact (cssSyndromeSign_pauli_commute P Q horth p hp phase).eq.symm

theorem syndromeDressedPauli_square (p : Binary I) (hp : stabilizerSyndrome checks p = 0) (phase : Syn → Bit) :
    syndromeDressedPauli P Q horth p phase * syndromeDressedPauli P Q horth p phase = 1 := by
  unfold syndromeDressedPauli
  rw [(cssSyndromeSign_pauli_commute P Q horth p hp phase).symm.mul_mul_mul_comm,
    toHermitianQubitOperator_square, cssSyndromeSign_square, one_mul]

theorem syndromeDressedPauli_anticommute (p q : Binary I)
    (hp : stabilizerSyndrome checks p = 0) (hq : stabilizerSyndrome checks q = 0)
    (hpq : ¬ PauliSymplectic.Commutes p q) (a b : Syn → Bit) :
    syndromeDressedPauli P Q horth p a * syndromeDressedPauli P Q horth q b =
      -(syndromeDressedPauli P Q horth q b * syndromeDressedPauli P Q horth p a) := by
  have hs : cssSyndromeSign P Q horth a * cssSyndromeSign P Q horth b =
      cssSyndromeSign P Q horth b * cssSyndromeSign P Q horth a := by
    rw [cssSyndromeSign_mul, cssSyndromeSign_mul]
    congr 1
    funext s
    exact add_comm _ _
  unfold syndromeDressedPauli
  rw [(cssSyndromeSign_pauli_commute P Q horth q hq a).symm.mul_mul_mul_comm,
    (cssSyndromeSign_pauli_commute P Q horth p hp b).symm.mul_mul_mul_comm,
    toHermitianQubitOperator_anticommute_of_not_commutes p q hpq, hs, neg_mul]

private theorem binaryPhaseScalar_injective : Function.Injective binaryPhaseScalar := by
  intro a b hab
  have hvals : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases hvals a with rfl | rfl <;> rcases hvals b with rfl | rfl <;>
    norm_num [binaryPhaseScalar_zero, binaryPhaseScalar_one] at *

private theorem projector_apply_eq_zero_of_row_mismatch (s : Syn) (j : κZ ⊕ κX) (u : Reg) (t : Bit)
    (heig : toQubitOperator (checks j) u = binaryPhaseScalar t • u) (hbad : s j ≠ t) :
    E s u = 0 := by
  have hn : stabilizerSyndrome checks (checks j) = 0 := by
    funext k
    exact (stabilizerSyndromeBit_eq_zero_iff_commutes _ _).mpr (checks_commute P Q horth j k)
  have hc := pauli_mul_projector_add P Q horth (checks j) s
  rw [hermitian_row, hn, add_zero] at hc
  have h := congrArg (fun A : Operator Reg => A u) (row_mul_projector P Q horth s j)
  rw [hc] at h
  change E s (toQubitOperator (checks j) u) = binaryPhaseScalar (s j) • E s u at h
  rw [heig, map_smul] at h
  by_contra hne
  exact hbad (binaryPhaseScalar_injective ((smul_left_injective ℂ hne) h.symm))

/-- A sign controlled only by selected rows is diagonal on every
common eigenvector of those rows, with no hypothesis on other rows. -/
theorem cssSyndromeSign_apply_of_selected_rows {K : Type} (select : K → κZ ⊕ κX)
    (t : Bits K) (phase : Bits K → Bit) (u : Reg)
    (hu : ∀ j, toQubitOperator (checks (select j)) u = binaryPhaseScalar (t j) • u) :
    cssSyndromeSign P Q horth (fun s => phase (s ∘ select)) u = binaryPhaseScalar (phase t) • u := by
  classical
  have ht (s : Syn) : binaryPhaseScalar (phase (s ∘ select)) • E s u = binaryPhaseScalar (phase t) • E s u := by
    by_cases he : s ∘ select = t
    · rw [he]
    · have hh : ∃ j, s (select j) ≠ t j := by by_contra! h; exact he (funext h)
      obtain ⟨j, hj⟩ := hh
      rw [projector_apply_eq_zero_of_row_mismatch P Q horth s (select j) u (t j) (hu j) hj, smul_zero, smul_zero]
  simp only [cssSyndromeSign, LinearMap.sum_apply, LinearMap.smul_apply, ht]
  rw [← Finset.smul_sum, ← LinearMap.sum_apply, sum_projector, Module.End.one_apply]

end

end QLDPCEncoding
