import QLDPCEncoding.NativeGibbs
import QLDPCEncoding.PauliCosetBoundary

/-!
# Excitation energy on the physical Pauli quotient

The two check maps annihilate their opposite stabilizer row spaces.
Their joint syndrome defines the native excitation energy on the quotient.
Small-error soundness in both components gives its confinement bound.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance

noncomputable section

variable {ι κZ κX : Type} [Fintype ι] [DecidableEq ι] [Fintype κZ] [Fintype κX]
variable (P : Bits ι →ₗ[Bit] Bits κZ) (Q : Bits ι →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode P)
local notation "Ω" => CSSPauliCoset SX SZ

def cssPauliSyndromePair : Bits ι × Bits ι →ₗ[Bit] Bits (κZ ⊕ κX) where
  toFun e := Sum.elim (P e.1) (Q e.2)
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c e := by funext i; cases i <;> simp

include horth in
private theorem stabilizer_le_ker_cssPauliSyndromePair : (SX).prod SZ ≤ (cssPauliSyndromePair P Q).ker := by
  have hX : SX ≤ P.ker := by
    change SX ≤ (parityCheckKernelCode P).carrier
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    apply (parityCheckRows_orthogonal_iff_rowCode_le_dual Q P).mp
    intro q p
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
    exact horth p q
  have hZ : SZ ≤ Q.ker := by
    change SZ ≤ (parityCheckKernelCode Q).carrier
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    exact (parityCheckRows_orthogonal_iff_rowCode_le_dual P Q).mp horth
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  apply LinearMap.mem_ker.mpr
  change Sum.elim (P x) (Q z) = 0
  rw [LinearMap.mem_ker.mp (hX hx), LinearMap.mem_ker.mp (hZ hz)]
  funext i
  cases i <;> rfl

/-- The literal syndrome is independent of the stabilizer representative. -/
def cssCosetSyndrome : Ω →ₗ[Bit] Bits (κZ ⊕ κX) :=
  ((SX).prod SZ).liftQ (cssPauliSyndromePair P Q) (stabilizer_le_ker_cssPauliSyndromePair P Q horth)

theorem cssCosetSyndrome_mk (x z : Bits ι) :
    cssCosetSyndrome P Q horth (((SX).prod SZ).mkQ (x, z)) = Sum.elim (P x) (Q z) := rfl

def cssCosetEnergy (gap : κZ ⊕ κX → ℝ) (e : Ω) : ℝ := syndromeEnergy gap (cssCosetSyndrome P Q horth e)

@[simp] theorem cssCosetEnergy_zero (gap : κZ ⊕ κX → ℝ) : cssCosetEnergy P Q horth gap 0 = 0 := by
  simp [cssCosetEnergy, syndromeEnergy]

theorem syndromeEnergy_ge_weight {κ : Type} [Fintype κ] (gap : κ → ℝ) (J : ℝ) (hJ : ∀ a, J ≤ gap a)
    (w : Bits κ) : J * HammingWeight w ≤ syndromeEnergy gap w := by
  have hw : (HammingWeight w : ℝ) = ∑ a, if w a ≠ 0 then 1 else 0 := by
    simp [HammingWeight, hammingSupport, Finset.card_filter, Nat.cast_sum]
  rw [hw, syndromeEnergy, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by by_cases ha : w a = 0 <;> simp [ha, hJ a]

/-- If both component weights obey small-error soundness up to the
same radius, the full reduced Pauli weight obeys the energy barrier. -/
theorem cssCosetEnergy_confinement (gap : κZ ⊕ κX → ℝ) (J K radius : ℝ)
    (hJ : 0 ≤ J) (hg : ∀ a, J ≤ gap a) (hK : 0 < K)
    (hx : ∀ x : Bits ι, (cosetWeight HammingWeight (SX).toAddSubgroup x : ℝ) ≤ radius →
      (cosetWeight HammingWeight (SX).toAddSubgroup x : ℝ) ≤ K * HammingWeight (P x))
    (hz : ∀ z : Bits ι, (cosetWeight HammingWeight (SZ).toAddSubgroup z : ℝ) ≤ radius →
      (cosetWeight HammingWeight (SZ).toAddSubgroup z : ℝ) ≤ K * HammingWeight (Q z))
    (e : Ω) (he : (cssCosetWeight SX SZ e : ℝ) ≤ radius) :
    (J / K) * cssCosetWeight SX SZ e ≤ cssCosetEnergy P Q horth gap e := by
  obtain ⟨⟨x, z⟩, rfl⟩ := ((SX).prod SZ).mkQ_surjective e
  let b := pauliOfComponents x z
  have hw : cssCosetWeight SX SZ (((SX).prod SZ).mkQ (x, z)) = cssReducedWeight SX SZ b := cssCosetWeight_mk SX SZ x z
  rw [hw] at he ⊢
  have ⟨hbX, hbZ⟩ := component_cosetWeights_le SX SZ b
  have hX : (cosetWeight HammingWeight (SX).toAddSubgroup x : ℝ) ≤ cssReducedWeight SX SZ b := by exact_mod_cast hbX
  have hZ : (cosetWeight HammingWeight (SZ).toAddSubgroup z : ℝ) ≤ cssReducedWeight SX SZ b := by exact_mod_cast hbZ
  have hs : (cssReducedWeight SX SZ b : ℝ) ≤
      (cosetWeight HammingWeight (SX).toAddSubgroup x : ℝ) + (cosetWeight HammingWeight (SZ).toAddSubgroup z : ℝ) := by
    exact_mod_cast cssReducedWeight_le_sum SX SZ b
  have hl := hs.trans (add_le_add (hx x (hX.trans he)) (hz z (hZ.trans he)))
  have hh := syndromeEnergy_ge_weight gap J hg (Sum.elim (P x) (Q z))
  rw [hammingWeight_sum_elim, Nat.cast_add] at hh
  unfold cssCosetEnergy
  rw [cssCosetSyndrome_mk]
  calc
    _ ≤ (J / K) * (K * HammingWeight (P x) + K * HammingWeight (Q z)) :=
      mul_le_mul_of_nonneg_left hl (div_nonneg hJ hK.le)
    _ = J * ((HammingWeight (P x) : ℝ) + HammingWeight (Q z)) := by field_simp
    _ ≤ _ := hh

end

end QLDPCEncoding
