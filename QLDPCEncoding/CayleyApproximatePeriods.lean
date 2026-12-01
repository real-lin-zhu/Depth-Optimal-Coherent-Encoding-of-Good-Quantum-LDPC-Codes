import QLDPCEncoding.CayleyTranslateSignatures
import Mathlib.GroupTheory.Index

/-!
# A bounded-index subgroup from close translates
-/

namespace QLDPCEncoding

open scoped symmDiff

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
@[simp] theorem rightTranslate_one (B : Finset G) : rightTranslate B 1 = B := by
  ext x
  simp

omit [Fintype G] [DecidableEq G] in
theorem rightTranslate_rightTranslate (B : Finset G) (s t : G) :
    rightTranslate (rightTranslate B s) t = rightTranslate B (s * t) := by
  ext x
  simp [mul_inv_rev, mul_assoc]

omit [Fintype G] in
theorem card_symmDiff_rightTranslate (B C : Finset G) (t : G) :
    (rightTranslate B t ∆ rightTranslate C t).card = (B ∆ C).card := by
  have he : rightTranslate B t ∆ rightTranslate C t = rightTranslate (B ∆ C) t := by
    ext x
    simp only [mem_rightTranslate, Finset.mem_symmDiff]
  rw [he, card_rightTranslate]

omit [Fintype G] in
theorem card_symmDiff_rightTranslates (B : Finset G) (s t : G) :
    (rightTranslate B s ∆ rightTranslate B t).card = (B ∆ rightTranslate B (t * s⁻¹)).card := by
  rw [← card_symmDiff_rightTranslate _ _ s⁻¹, rightTranslate_rightTranslate,
    rightTranslate_rightTranslate, mul_inv_cancel, rightTranslate_one]

private theorem rightTranslate_distance_mul_le (B : Finset G) (s t : G) :
    (B ∆ rightTranslate B (s * t)).card ≤ (B ∆ rightTranslate B s).card + (B ∆ rightTranslate B t).card := by
  have h := card_symmDiff_triangle B (rightTranslate B t) (rightTranslate B (s * t))
  rw [card_symmDiff_rightTranslates, mul_inv_cancel_right, add_comm] at h
  exact h

private theorem rightTranslate_distance_inv (B : Finset G) (t : G) :
    (B ∆ rightTranslate B t⁻¹).card = (B ∆ rightTranslate B t).card := by
  rw [← card_symmDiff_rightTranslate _ _ t, rightTranslate_rightTranslate, inv_mul_cancel, rightTranslate_one,
    symmDiff_comm]

set_option maxHeartbeats 1300000 in
/-- Small symmetric differences of a set and its translates are closed
under products. The signatures bound the index of that subgroup. -/
theorem exists_closeTranslateSubgroup (S B : Finset G) {θ η : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hη : 0 < η) (hSmall : HasSmallCayleyExpansion S θ η) (ell : ℕ) (hEll : 1 ≤ θ * (ell : ℝ))
    (hClose : 2 * (2 * ((cayleyCrossings S B).card : ℝ) / η) ≤ θ * Fintype.card G)
    (hCode : 2 * ((ell : ℝ) ^ 2 * (cayleyCrossings S B).card / η) ≤ θ * Fintype.card G) :
    ∃ K : Subgroup G, (∀ t : K, ((B ∆ rightTranslate B t.val).card : ℝ) ≤ 2 * (cayleyCrossings S B).card / η) ∧
      Fintype.card G ≤ 2 ^ ell * Nat.card K := by
  classical
  let b := (cayleyCrossings S B).card
  let dist (t : G) := (B ∆ rightTranslate B t).card
  have hNear (t : G) (h : (dist t : ℝ) ≤ θ * Fintype.card G) :
      (dist t : ℝ) ≤ 2 * (b : ℝ) / η := by
    have he := card_cayleyCrossings_symmDiff_le S B (rightTranslate B t)
    rw [card_cayleyCrossings_rightTranslate, ← two_mul] at he
    have hh : ((cayleyCrossings S (B ∆ rightTranslate B t)).card : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast he
    apply (le_div_iff₀ hη).mpr
    exact (mul_comm _ _).le.trans ((hSmall _ h).trans hh)
  let K : Subgroup G :=
    { carrier := {t | (dist t : ℝ) ≤ θ * Fintype.card G}
      one_mem' := by
        change (dist 1 : ℝ) ≤ θ * Fintype.card G
        simp [dist]
        positivity
      mul_mem' := by
        intro s t hs ht
        change (dist (s * t) : ℝ) ≤ θ * Fintype.card G
        have he : (dist (s * t) : ℝ) ≤ (dist s : ℝ) + dist t := by
          exact_mod_cast rightTranslate_distance_mul_le B s t
        linarith only [he, hNear s hs, hNear t ht, hClose]
      inv_mem' := by
        intro t ht
        change ((B ∆ rightTranslate B t⁻¹).card : ℝ) ≤ θ * Fintype.card G
        rw [rightTranslate_distance_inv]
        exact ht }
  let : Fintype K := Fintype.ofFinite _
  refine ⟨K, fun t => hNear t.val t.property, ?_⟩
  obtain ⟨cells, hCells, hEx⟩ := exists_translate_signatures S B hθ hθ' hη hSmall ell hEll
  choose signature hSignature using hEx
  have hPeriod {s t : G} (he : signature t = signature s) : t * s⁻¹ ∈ K := by
    let U := (signature t).val.biUnion id
    have hS : ((rightTranslate B s ∆ U).card : ℝ) ≤ (ell : ℝ) ^ 2 * b / η := by
      simpa only [U, he] using hSignature s
    have hT : ((U ∆ rightTranslate B t).card : ℝ) ≤ (ell : ℝ) ^ 2 * b / η := by
      rw [symmDiff_comm U]
      exact hSignature t
    have hDist : (dist (t * s⁻¹) : ℝ) ≤ ((rightTranslate B s ∆ U).card : ℝ) +
        ((U ∆ rightTranslate B t).card : ℝ) := by
      change (((B ∆ rightTranslate B (t * s⁻¹)).card : ℕ) : ℝ) ≤ _
      rw [← card_symmDiff_rightTranslates]
      exact_mod_cast card_symmDiff_triangle (rightTranslate B s) U (rightTranslate B t)
    change (dist (t * s⁻¹) : ℝ) ≤ θ * Fintype.card G
    linarith only [hS, hT, hDist, hCode]
  let rep (c : cells.powerset) : G := if h : ∃ t, signature t = c then Classical.choose h else 1
  have hRep (t : G) : signature (rep (signature t)) = signature t := by
    have he : ∃ s, signature s = signature t := ⟨t, rfl⟩
    simp only [rep, dif_pos he]
    exact Classical.choose_spec he
  let encode (t : G) : cells.powerset × K :=
    (signature t, ⟨t * (rep (signature t))⁻¹, hPeriod (hRep t).symm⟩)
  have hInj : Function.Injective encode := by
    intro s t h
    have hSig : signature s = signature t := congrArg Prod.fst h
    have he : s * (rep (signature s))⁻¹ = t * (rep (signature t))⁻¹ :=
      congrArg (fun v : cells.powerset × K => v.2.val) h
    rw [hSig] at he
    exact mul_right_cancel he
  have hCard := Fintype.card_le_of_injective encode hInj
  rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset] at hCard
  simpa only [Nat.card_eq_fintype_card (α := K)] using
    hCard.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hCells))

end

end QLDPCEncoding
