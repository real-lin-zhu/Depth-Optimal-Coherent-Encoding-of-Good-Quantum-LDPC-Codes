import QLDPCEncoding.CutRank
import Mathlib.Data.Finset.Powerset

/-!
# Distance constraints on an intermediate core

Two sufficiently short messages with the same core load yield a short
systematic word supported only by the direct part of the transfer.
-/

namespace QLDPCEncoding

open QEC.Coding

variable {I O C : Type*} [Fintype I] [Fintype O] [Fintype C]
  [DecidableEq I] [DecidableEq O] [DecidableEq C]

private theorem weight_direct_transfer_le (D : Bits I →ₗ[Bit] Bits O) (σ : ℕ)
    (hD : ∀ i, HammingWeight (D (Pi.single i 1)) ≤ σ) (w : Bits I) :
    HammingWeight w + HammingWeight (D w) ≤ (1 + σ) * HammingWeight w := by
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_left (weight_apply_le_column_bound D σ hD w) _

omit [Fintype C] [DecidableEq C] in
private theorem core_load_injOn (D : Bits I →ₗ[Bit] Bits O) (B : Bits I →ₗ[Bit] Bits C)
    (A : Bits C →ₗ[Bit] Bits O) (d σ u : ℕ)
    (hD : ∀ i, HammingWeight (D (Pi.single i 1)) ≤ σ)
    (hd : ∀ z : Bits I, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (D z + A (B z)))
    (hu : 2 * u * (1 + σ) < d) : Set.InjOn B {z : Bits I | HammingWeight z ≤ u} := by
  intro x hx y hy he
  by_contra hxy
  have hne : x + y ≠ 0 := by
    intro h
    exact hxy (by simpa only [add_assoc, binary_add_self, add_zero, zero_add] using congrArg (· + y) h)
  have hB : B (x + y) = 0 := by rw [map_add, he, binary_add_self]
  have hweight : HammingWeight (x + y) ≤ 2 * u := by
    rw [two_mul]
    exact (HammingWeight_add_le x y).trans (Nat.add_le_add hx hy)
  have h := hd (x + y) hne
  rw [hB, map_zero, add_zero] at h
  have hu' : (1 + σ) * HammingWeight (x + y) ≤ 2 * u * (1 + σ) := by
    rw [Nat.mul_comm (2 * u)]
    exact Nat.mul_le_mul_left _ hweight
  exact (not_le_of_gt hu) (h.trans ((weight_direct_transfer_le D σ hD _).trans hu'))

private def binarySupportEquiv : Bits I ≃ Finset I where
  toFun := hammingSupport
  invFun s i := if i ∈ s then 1 else 0
  left_inv w := by
    have hone : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
    funext i
    by_cases h : w i = 0
    · simp [hammingSupport, h]
    · simp [hammingSupport, hone _ h]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [hammingSupport, h]

/-- The core loads distinguish every message of weight at most `u`,
so the core's dimension must store the whole binary Hamming ball. -/
theorem core_packing (D : Bits I →ₗ[Bit] Bits O) (B : Bits I →ₗ[Bit] Bits C)
    (A : Bits C →ₗ[Bit] Bits O) (d σ u : ℕ)
    (hD : ∀ i, HammingWeight (D (Pi.single i 1)) ≤ σ)
    (hd : ∀ z : Bits I, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (D z + A (B z)))
    (hu : 2 * u * (1 + σ) < d) :
    ∑ i ∈ Finset.range (u + 1), (Fintype.card I).choose i ≤ 2 ^ Fintype.card C := by
  let family := (Finset.range (u + 1)).biUnion fun k => (Finset.univ : Finset I).powersetCard k
  have hmem (s : Finset I) : s ∈ family ↔ s.card ≤ u := by
    simp only [family, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨k, hk, hs⟩ => hs ▸ hk, fun hs => ⟨s.card, hs, rfl⟩⟩
  have hcard : family.card = ∑ i ∈ Finset.range (u + 1), (Fintype.card I).choose i := by
    dsimp only [family]
    rw [Finset.card_biUnion]
    · simp only [Finset.card_powersetCard, Finset.card_univ]
    · intro a _ b _ hne
      apply Finset.disjoint_left.mpr
      intro s ha hb
      exact hne ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
  let read (s : family) : Bits I := binarySupportEquiv.symm s.val
  have hw (s : family) : read s ∈ {z : Bits I | HammingWeight z ≤ u} := by
    change (binarySupportEquiv (read s)).card ≤ u
    rw [show binarySupportEquiv (read s) = s.val from binarySupportEquiv.apply_symm_apply _]
    exact (hmem _).mp s.property
  have hi : Function.Injective (fun s : family => B (read s)) := by
    intro s t h
    apply Subtype.ext
    exact binarySupportEquiv.symm.injective (core_load_injOn D B A d σ u hD hd hu (hw s) (hw t) h)
  have h := Fintype.card_le_of_injective _ hi
  rwa [Fintype.card_coe, Fintype.card_fun, ZMod.card, hcard] at h

/-- If the core dimension is smaller than the free dimension, a short
message lies in the kernel of the core load. -/
theorem distance_le_of_smaller_core (D : Bits I →ₗ[Bit] Bits O) (B : Bits I →ₗ[Bit] Bits C)
    (A : Bits C →ₗ[Bit] Bits O) (d σ : ℕ) (hsmall : Fintype.card C < Fintype.card I)
    (hD : ∀ i, HammingWeight (D (Pi.single i 1)) ≤ σ)
    (hd : ∀ z : Bits I, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (D z + A (B z))) :
    d ≤ (1 + σ) * (Fintype.card C + 1) := by
  have hrank : cutRank B Finset.univ ∅ ≤ Fintype.card C := by
    apply (Submodule.finrank_le _).trans
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨z, hz, hw, hzero⟩ := short_word_of_cut B LinearMap.id Finset.univ ∅ Finset.univ (Fintype.card C)
    (by simp) hrank (by simpa only [Finset.card_univ] using hsmall)
  have he : B z = 0 := funext fun i => hzero i (Finset.notMem_empty i)
  have h := hd z hz
  rw [he, map_zero, add_zero] at h
  exact h.trans ((weight_direct_transfer_le D σ hD z).trans (Nat.mul_le_mul_left _ hw))

end QLDPCEncoding
