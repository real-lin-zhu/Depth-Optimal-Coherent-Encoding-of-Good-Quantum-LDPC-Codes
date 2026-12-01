import QLDPCEncoding.CayleyBoundaries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right translates under a small-set expansion hypothesis

A maximal partition into large cells can be refined by no translate.
Consequently each translate is close to a union of those cells.
-/

namespace QLDPCEncoding

open scoped symmDiff

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def HasSmallCayleyExpansion (S : Finset G) (θ η : ℝ) : Prop :=
  ∀ B : Finset G, (B.card : ℝ) ≤ θ * Fintype.card G → η * B.card ≤ (cayleyCrossings S B).card

private def LargeCayleyPartition (S B : Finset G) (θ : ℝ) (cells : Finset (Finset G)) : Prop :=
  cells.biUnion id = Finset.univ ∧ (cells : Set (Finset G)).PairwiseDisjoint id ∧
    ∀ C ∈ cells, θ * (Fintype.card G : ℝ) < C.card ∧
      (cayleyCrossings S C).card ≤ (cells.card - 1) * (cayleyCrossings S B).card

private theorem largerCayleyPartition {S B C T : Finset G} {θ : ℝ} {cells : Finset (Finset G)}
    (hθ : 0 ≤ θ) (hP : LargeCayleyPartition S B θ cells) (hC : C ∈ cells)
    (hBoundary : (cayleyCrossings S T).card ≤ (cayleyCrossings S B).card)
    (hIn : θ * (Fintype.card G : ℝ) < (C ∩ T).card)
    (hOut : θ * (Fintype.card G : ℝ) < (C \ T).card) :
    ∃ P', LargeCayleyPartition S B θ P' ∧ cells.card < P'.card := by
  let A := C ∩ T
  let D := C \ T
  let rest := cells.erase C
  let P' := insert A (insert D rest)
  have hAs : A ⊆ C := Finset.inter_subset_left
  have hDs : D ⊆ C := Finset.sdiff_subset
  have hA' : (0 : ℝ) < A.card := lt_of_le_of_lt (by positivity) hIn
  have hD' : (0 : ℝ) < D.card := lt_of_le_of_lt (by positivity) hOut
  have hA : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA')
  have hD : D.Nonempty := Finset.card_pos.mp (by exact_mod_cast hD')
  have hRest {E : Finset G} (hE : E ∈ rest) : Disjoint C E :=
    hP.2.1 hC (Finset.mem_erase.mp hE).2 (Finset.mem_erase.mp hE).1.symm
  have hAD : Disjoint A D := Finset.disjoint_left.mpr fun x hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  have hAmissing : A ∉ insert D rest := by
    rintro h
    rcases Finset.mem_insert.mp h with hEq | hRestA
    · obtain ⟨x, hx⟩ := hA
      exact Finset.disjoint_left.mp hAD hx (hEq ▸ hx)
    · obtain ⟨x, hx⟩ := hA
      exact Finset.disjoint_left.mp (hRest hRestA) (hAs hx) hx
  have hDmissing : D ∉ rest := by
    intro h
    obtain ⟨x, hx⟩ := hD
    exact Finset.disjoint_left.mp (hRest h) (hDs hx) hx
  have hSize : P'.card = cells.card + 1 := by
    have hPos := Finset.card_pos.mpr (show cells.Nonempty from ⟨C, hC⟩)
    simp only [P', Finset.card_insert_of_notMem hAmissing, Finset.card_insert_of_notMem hDmissing,
      rest, Finset.card_erase_of_mem hC]
    omega
  have hPWrest : (rest : Set (Finset G)).PairwiseDisjoint id := fun _ hX _ hY hne =>
    hP.2.1 (Finset.erase_subset _ _ hX) (Finset.erase_subset _ _ hY) hne
  have hPWD : (insert D (rest : Set (Finset G))).PairwiseDisjoint id :=
    hPWrest.insert_of_notMem hDmissing (fun E hE => (hRest hE).mono_left hDs)
  have hPW : (P' : Set (Finset G)).PairwiseDisjoint id := by
    simp only [P', Finset.coe_insert]
    apply hPWD.insert
    intro E hE _
    rcases Set.mem_insert_iff.mp hE with rfl | hE
    · exact hAD
    · exact (hRest hE).mono_left hAs
  have hCover : P'.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    have hx : x ∈ cells.biUnion id := by rw [hP.1]; exact Finset.mem_univ _
    obtain ⟨E, hE, hx⟩ := Finset.mem_biUnion.mp hx
    by_cases he : E = C
    · subst E
      by_cases ht : x ∈ T
      · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_insert_self _ _, Finset.mem_inter.mpr ⟨hx, ht⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨D, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.mem_sdiff.mpr ⟨hx, ht⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨E,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hE⟩)), hx⟩
  refine ⟨P', ⟨hCover, hPW, ?_⟩, by omega⟩
  intro E hE
  have hExtra : (cayleyCrossings S C).card + (cayleyCrossings S T).card ≤
      (P'.card - 1) * (cayleyCrossings S B).card := by
    rw [hSize, Nat.add_sub_cancel]
    refine (Nat.add_le_add (hP.2.2 C hC).2 hBoundary).trans_eq ?_
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨C, hC⟩)]
  rcases Finset.mem_insert.mp hE with rfl | hE
  · exact ⟨hIn, (card_cayleyCrossings_inter_le S C T).trans hExtra⟩
  rcases Finset.mem_insert.mp hE with rfl | hE
  · exact ⟨hOut, (card_cayleyCrossings_sdiff_le S C T).trans hExtra⟩
  obtain ⟨hSizeE, hCutE⟩ := hP.2.2 E (Finset.mem_erase.mp hE).2
  exact ⟨hSizeE, hCutE.trans (Nat.mul_le_mul_right _ (by omega))⟩

set_option maxHeartbeats 1100000 in
/-- With a positive small-set bound, a bounded number of cells describe
the right translates of any set up to an error proportional to its boundary. -/
theorem exists_translate_signatures (S B : Finset G) {θ η : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hη : 0 < η) (hSmall : HasSmallCayleyExpansion S θ η) (ell : ℕ) (hEll : 1 ≤ θ * (ell : ℝ)) :
    ∃ cells : Finset (Finset G), cells.card ≤ ell ∧ ∀ t : G, ∃ chosen : cells.powerset,
      ((rightTranslate B t ∆ chosen.val.biUnion id).card : ℝ) ≤
        (ell : ℝ) ^ 2 * (cayleyCrossings S B).card / η := by
  classical
  let candidates := (Finset.univ : Finset (Finset (Finset G))).filter (LargeCayleyPartition S B θ)
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hOne : LargeCayleyPartition S B θ {Finset.univ} := by
    refine ⟨by simp, by simp, ?_⟩
    intro C hC
    have hC' := Finset.mem_singleton.mp hC
    subst C
    refine ⟨?_, by simp [cayleyCrossings]⟩
    simpa only [Finset.card_univ, one_mul] using mul_lt_mul_of_pos_right hθ' hN
  obtain ⟨cells, hCells, hMax⟩ := candidates.exists_max_image Finset.card
    ⟨{Finset.univ}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOne⟩⟩
  have hP := (Finset.mem_filter.mp hCells).2
  have hSum : (∑ C ∈ cells, C.card) = Fintype.card G := by
    calc
      _ = (cells.biUnion id).card := (Finset.card_biUnion hP.2.1).symm
      _ = _ := by rw [hP.1, Finset.card_univ]
  have hEll' : cells.card ≤ ell := by
    have h := Finset.sum_le_sum (s := cells) (fun C hC => (hP.2.2 C hC).1.le)
    have hc : (cells.card : ℝ) * (θ * Fintype.card G) ≤ Fintype.card G := by
      simpa only [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hSum] using h
    have hSmall' : θ * (cells.card : ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hN
      calc
        _ = (cells.card : ℝ) * (θ * Fintype.card G) := by ring
        _ ≤ _ := by simpa only [one_mul] using hc
    exact_mod_cast le_of_mul_le_mul_left (hSmall'.trans hEll) hθ
  refine ⟨cells, hEll', fun t => ?_⟩
  let T := rightTranslate B t
  let b := (cayleyCrossings S B).card
  let chosen := cells.filter (fun C => θ * (Fintype.card G : ℝ) < (C ∩ T).card)
  have hNoSplit {C : Finset G} (hC : C ∈ cells) (hChoose : C ∈ chosen) :
      ((C \ T).card : ℝ) ≤ θ * Fintype.card G := by
    by_contra! h
    obtain ⟨P', hP', hLt⟩ := largerCayleyPartition hθ.le hP hC (card_cayleyCrossings_rightTranslate S B t).le
      (Finset.mem_filter.mp hChoose).2 h
    exact hLt.not_ge (hMax P' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩))
  refine ⟨⟨chosen, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
  let error (C : Finset G) := if C ∈ chosen then C \ T else C ∩ T
  have hErrSize (C : Finset G) (hC : C ∈ cells) : ((error C).card : ℝ) ≤ θ * Fintype.card G := by
    by_cases hc : C ∈ chosen
    · simpa only [error, if_pos hc] using hNoSplit hC hc
    · have he : ¬ θ * (Fintype.card G : ℝ) < (C ∩ T).card := fun h => hc (Finset.mem_filter.mpr ⟨hC, h⟩)
      simpa only [error, if_neg hc] using le_of_not_gt he
  have hErrCut (C : Finset G) (hC : C ∈ cells) : (cayleyCrossings S (error C)).card ≤ ell * b := by
    have hExtra : (cayleyCrossings S C).card + (cayleyCrossings S T).card ≤ ell * b := calc
      _ ≤ (cells.card - 1) * b + b := Nat.add_le_add (hP.2.2 C hC).2 (card_cayleyCrossings_rightTranslate S B t).le
      _ = cells.card * b := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨C, hC⟩)]
      _ ≤ _ := Nat.mul_le_mul_right _ hEll'
    by_cases hc : C ∈ chosen
    · simpa only [error, if_pos hc] using (card_cayleyCrossings_sdiff_le S C T).trans hExtra
    · simpa only [error, if_neg hc] using (card_cayleyCrossings_inter_le S C T).trans hExtra
  have hErr : T ∆ chosen.biUnion id ⊆ cells.biUnion error := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hx, hn⟩ | ⟨hx, hn⟩
    · obtain ⟨C, hc, hxC⟩ := Finset.mem_biUnion.mp (show x ∈ cells.biUnion id from hP.1.symm ▸ Finset.mem_univ x)
      change x ∈ C at hxC
      have hc' : C ∉ chosen := fun h => hn (Finset.mem_biUnion.mpr ⟨C, h, hxC⟩)
      exact Finset.mem_biUnion.mpr ⟨C, hc, by simpa only [error, if_neg hc'] using Finset.mem_inter.mpr ⟨hxC, hx⟩⟩
    · obtain ⟨C, hc, hxC⟩ := Finset.mem_biUnion.mp hx
      change x ∈ C at hxC
      exact Finset.mem_biUnion.mpr ⟨C, (Finset.mem_filter.mp hc).1, by
        simpa only [error, if_pos hc] using Finset.mem_sdiff.mpr ⟨hxC, hn⟩⟩
  have hBound (C : Finset G) (hC : C ∈ cells) : ((error C).card : ℝ) ≤ (ell : ℝ) * b / η := by
    apply (le_div_iff₀ hη).mpr
    have hNat : ((cayleyCrossings S (error C)).card : ℝ) ≤ (ell : ℝ) * b := by exact_mod_cast hErrCut C hC
    exact (mul_comm _ _).le.trans ((hSmall (error C) (hErrSize C hC)).trans hNat)
  calc
    _ ≤ ((cells.biUnion error).card : ℝ) := by exact_mod_cast Finset.card_le_card hErr
    _ ≤ (∑ C ∈ cells, ((error C).card : ℝ)) := by
      exact_mod_cast (Finset.card_biUnion_le (s := cells) (t := error))
    _ ≤ ∑ _C ∈ cells, (ell : ℝ) * b / η := Finset.sum_le_sum hBound
    _ = (cells.card : ℝ) * ((ell : ℝ) * b / η) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ell : ℝ) * ((ell : ℝ) * b / η) := mul_le_mul_of_nonneg_right (by exact_mod_cast hEll') (by positivity)
    _ = _ := by ring

end

end QLDPCEncoding
