import QLDPCEncoding.SyndromeClustering
import QEC.Coding.QuantumTanner.RobustnessTransport

/-!
# Relabelling the physical coordinates of CSS checks
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.QuantumTanner

noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def coordinateWordEquiv (e : I ≃ J) : Bits J ≃ₗ[Bit] Bits I :=
  LinearEquiv.funCongrLeft Bit Bit e

theorem coordinateWordEquiv_pairing (e : I ≃ J) (x y : Bits J) :
    wordPairing (coordinateWordEquiv e x) (coordinateWordEquiv e y) = wordPairing x y := by
  simp only [wordPairing_apply, dotProduct]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem coordinateWordEquiv_weight (e : I ≃ J) (x : Bits J) :
    HammingWeight (coordinateWordEquiv e x) = HammingWeight x :=
  hammingWeight_comp_equiv e x

/-- The same check outcomes with the physical wires indexed by `I`. -/
def reindexCSSCheck (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K) : Bits I →ₗ[Bit] Bits K :=
  P.comp (coordinateWordEquiv e).symm.toLinearMap

@[simp]
theorem reindexCSSCheck_apply_equiv (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K) (x : Bits J) :
    reindexCSSCheck e P (coordinateWordEquiv e x) = P x := by
  simp [reindexCSSCheck]

theorem reindexCSSCheck_surjective (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K)
    (h : Function.Surjective P) : Function.Surjective (reindexCSSCheck e P) :=
  h.comp (coordinateWordEquiv e).symm.surjective

private theorem reindexCSSCheck_transpose (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K) (y : Bits K) :
    wordLinearMapTranspose (reindexCSSCheck e P) y = coordinateWordEquiv e (wordLinearMapTranspose P y) := by
  apply sub_eq_zero.mp
  apply (wordPairing_nondegenerate (F := Bit) (ι := I)).1
  intro x
  obtain ⟨z, rfl⟩ := (coordinateWordEquiv e).surjective x
  rw [map_sub, LinearMap.sub_apply, wordPairing_wordLinearMapTranspose, reindexCSSCheck_apply_equiv,
    coordinateWordEquiv_pairing, wordPairing_wordLinearMapTranspose, sub_self]

theorem reindexCSSCheck_row (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K) (k : K) :
    parityCheckRow (reindexCSSCheck e P) k = coordinateWordEquiv e (parityCheckRow P k) :=
  reindexCSSCheck_transpose e P _

theorem reindexCSSChecks_orthogonal {L : Type} [Fintype L] (e : I ≃ J)
    (P : Bits J →ₗ[Bit] Bits K) (Q : Bits J →ₗ[Bit] Bits L)
    (horth : ∀ k l, wordPairing (parityCheckRow P k) (parityCheckRow Q l) = 0) :
    ∀ k l, wordPairing (parityCheckRow (reindexCSSCheck e P) k) (parityCheckRow (reindexCSSCheck e Q) l) = 0 := by
  intro k l
  rw [reindexCSSCheck_row, reindexCSSCheck_row, coordinateWordEquiv_pairing, horth]

private theorem reindexCSSCheck_mem_rowCode (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K) (x : Bits J) :
    coordinateWordEquiv e x ∈ (parityCheckRowCode (reindexCSSCheck e P)).carrier ↔ x ∈ (parityCheckRowCode P).carrier := by
  simp only [mem_parityCheckRowCode, reindexCSSCheck_transpose, (coordinateWordEquiv e).injective.eq_iff]

theorem reindexCSSCheck_cosetWeight (e : I ≃ J) (P : Bits J →ₗ[Bit] Bits K) (x : Bits J) :
    cosetWeight HammingWeight (parityCheckRowCode (reindexCSSCheck e P)).carrier.toAddSubgroup (coordinateWordEquiv e x) =
      cosetWeight HammingWeight (parityCheckRowCode P).carrier.toAddSubgroup x := by
  unfold cosetWeight
  congr 1
  ext j
  constructor
  · rintro ⟨b, hb, hw⟩
    obtain ⟨y, rfl⟩ := (coordinateWordEquiv e).surjective b
    refine ⟨y, (reindexCSSCheck_mem_rowCode e P y).mp hb, ?_⟩
    rwa [← map_add, coordinateWordEquiv_weight] at hw
  · rintro ⟨y, hy, hw⟩
    refine ⟨coordinateWordEquiv e y, (reindexCSSCheck_mem_rowCode e P y).mpr hy, ?_⟩
    rwa [← map_add, coordinateWordEquiv_weight]

theorem SmallWeightSoundness.reindex {L : Type} [Fintype L] (e : I ≃ J)
    (P : Bits J →ₗ[Bit] Bits K) (Q : Bits J →ₗ[Bit] Bits L)
    {radius C : ℝ} (h : SmallWeightSoundness P (parityCheckRowCode Q).carrier radius C) :
    SmallWeightSoundness (reindexCSSCheck e P) (parityCheckRowCode (reindexCSSCheck e Q)).carrier radius C := by
  intro y
  obtain ⟨x, rfl⟩ := (coordinateWordEquiv e).surjective y
  simpa only [reindexCSSCheck_cosetWeight, reindexCSSCheck_apply_equiv] using h x

end

end QLDPCEncoding
