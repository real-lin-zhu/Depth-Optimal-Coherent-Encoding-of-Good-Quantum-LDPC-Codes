import QLDPCEncoding.CSSReducedWeight

/-!
# Clustering from small-error soundness

Low-syndrome words have a separated partition in the Hamming metric.
Translating by a kernel word acts on the partition and fixes a class
exactly when the word belongs to the stabilizer space.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance

noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

theorem cosetHammingWeight_add_le (S : Submodule Bit (Bits I)) (x y : Bits I) :
    cosetWeight HammingWeight S.toAddSubgroup (x + y) ≤
      cosetWeight HammingWeight S.toAddSubgroup x + cosetWeight HammingWeight S.toAddSubgroup y := by
  obtain ⟨a, ha, hw⟩ := exists_minimal_coset_representative HammingWeight S.toAddSubgroup x
  obtain ⟨b, hb, hv⟩ := exists_minimal_coset_representative HammingWeight S.toAddSubgroup y
  have hmin : cosetWeight HammingWeight S.toAddSubgroup (x + y) ≤ HammingWeight ((x + y) + (a + b)) := by
    unfold cosetWeight
    exact Nat.sInf_le ⟨a + b, S.add_mem ha hb, rfl⟩
  calc
    _ ≤ HammingWeight ((x + y) + (a + b)) := hmin
    _ = HammingWeight ((x + a) + (y + b)) := congrArg HammingWeight (by abel)
    _ ≤ _ := (HammingWeight_add_le _ _).trans_eq (congrArg₂ (· + ·) hw hv)

theorem cosetHammingWeight_le (S : Submodule Bit (Bits I)) (x : Bits I) :
    cosetWeight HammingWeight S.toAddSubgroup x ≤ HammingWeight x :=
  Nat.sInf_le ⟨0, S.zero_mem, by rw [add_zero]⟩

abbrev LowSyndromeWords (P : Bits I →ₗ[Bit] Bits K) (ε : ℝ) := {x : Bits I // (HammingWeight (P x) : ℝ) ≤ ε}

variable (P : Bits I →ₗ[Bit] Bits K) (S : Submodule Bit (Bits I))

def SmallWeightSoundness (radius C : ℝ) : Prop :=
  ∀ x : Bits I, (cosetWeight HammingWeight S.toAddSubgroup x : ℝ) ≤ radius →
    (cosetWeight HammingWeight S.toAddSubgroup x : ℝ) ≤ C * HammingWeight (P x)

private theorem near_lowSyndrome_words {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C) (hC : 0 ≤ C)
    (x y : LowSyndromeWords P ε) (hxy : (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) ≤ radius) :
    (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) ≤ 2 * C * ε := by
  have hw : (HammingWeight (P (x.val + y.val)) : ℝ) ≤ 2 * ε := by
    rw [map_add]
    have hb : (HammingWeight (P x.val + P y.val) : ℝ) ≤
        (HammingWeight (P x.val) : ℝ) + (HammingWeight (P y.val) : ℝ) := by
      exact_mod_cast HammingWeight_add_le (P x.val) (P y.val)
    linarith only [hb, x.property, y.property]
  exact (hP _ hxy).trans (by simpa only [← mul_assoc, mul_comm C 2] using mul_le_mul_of_nonneg_left hw hC)

/-- Nearby low-syndrome words are equivalent modulo small errors and
stabilizers. Transitivity uses the soundness bound again on the sum. -/
def lowSyndromeClusterSetoid {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius) : Setoid (LowSyndromeWords P ε) where
  r x y := (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) ≤ 2 * C * ε
  iseqv := by
    constructor
    · intro x
      rw [binary_add_self, (cosetHammingWeight_eq_zero_iff S 0).mpr S.zero_mem, Nat.cast_zero]
      positivity
    · intro x y hxy
      rwa [add_comm]
    · intro x y z hxy hyz
      have heq : x.val + z.val = (x.val + y.val) + (y.val + z.val) := by
        rw [add_assoc x.val, ← add_assoc y.val, binary_add_self, zero_add]
      have h := cosetHammingWeight_add_le S (x.val + y.val) (y.val + z.val)
      rw [← heq] at h
      have hw : (cosetWeight HammingWeight S.toAddSubgroup (x.val + z.val) : ℝ) ≤
          (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) +
          (cosetWeight HammingWeight S.toAddSubgroup (y.val + z.val) : ℝ) := by exact_mod_cast h
      apply near_lowSyndrome_words P S hP hC
      linarith only [hw, hxy, hyz, hr]

theorem lowSyndromeClusters_separated {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius) (x y : LowSyndromeWords P ε)
    (hcl : ¬ (lowSyndromeClusterSetoid P S hP hC hε hr).r x y) : radius < (HammingWeight (x.val + y.val) : ℝ) := by
  have hx : radius < (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) := by
    apply lt_of_not_ge
    exact fun hh => hcl (near_lowSyndrome_words P S hP hC x y hh)
  have hy : (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) ≤ HammingWeight (x.val + y.val) := by
    exact_mod_cast cosetHammingWeight_le S (x.val + y.val)
  exact hx.trans_le hy

def translateLowSyndromeWord {ε : ℝ} (c : P.ker) (x : LowSyndromeWords P ε) : LowSyndromeWords P ε :=
  ⟨x.val + c.val, by simpa only [map_add, LinearMap.mem_ker.mp c.property, add_zero] using x.property⟩

theorem translateLowSyndromeWord_clusters_iff {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius) (c : P.ker) (x y : LowSyndromeWords P ε) :
    (lowSyndromeClusterSetoid P S hP hC hε hr).r (translateLowSyndromeWord P c x) (translateLowSyndromeWord P c y) ↔
      (lowSyndromeClusterSetoid P S hP hC hε hr).r x y := by
  have h : (x.val + c.val) + (y.val + c.val) = x.val + y.val := by
    rw [add_add_add_comm, binary_add_self, add_zero]
  change (cosetWeight HammingWeight S.toAddSubgroup ((x.val + c.val) + (y.val + c.val)) : ℝ) ≤ 2 * C * ε ↔
    (cosetWeight HammingWeight S.toAddSubgroup (x.val + y.val) : ℝ) ≤ 2 * C * ε
  rw [h]

theorem translateLowSyndromeWord_fixes_cluster_iff {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius) (c : P.ker) (x : LowSyndromeWords P ε) :
    (lowSyndromeClusterSetoid P S hP hC hε hr).r x (translateLowSyndromeWord P c x) ↔ c.val ∈ S := by
  change (cosetWeight HammingWeight S.toAddSubgroup (x.val + (x.val + c.val)) : ℝ) ≤ 2 * C * ε ↔ c.val ∈ S
  rw [← add_assoc, binary_add_self, zero_add]
  constructor
  · intro h
    have hpos : 0 ≤ C * ε := mul_nonneg hC hε
    have hw := hP c.val (by linarith only [h, hr, hpos])
    rw [LinearMap.mem_ker.mp c.property, HammingWeight_zero, Nat.cast_zero, mul_zero] at hw
    exact (cosetHammingWeight_eq_zero_iff S c.val).mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hw))
  · intro h
    rw [(cosetHammingWeight_eq_zero_iff S c.val).mpr h, Nat.cast_zero]
    positivity

end

end QLDPCEncoding
