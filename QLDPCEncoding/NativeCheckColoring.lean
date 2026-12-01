import QLDPCEncoding.NativeCheckDegree
import QLDPCEncoding.NativeSyndromeWrite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum

/-!
# A bounded coloring of overlapping native checks

Checks with the same color have disjoint data wires. Each one has its
own flag and can use its two Hadamards and controlled single-site
factors during that color's time slots.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

section SupportColoring

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
  (support : κ → Finset ι)

def checksContaining (p : ι) : Finset κ := Finset.univ.filter (fun a => p ∈ support a)

private def overlappingChecks (a : κ) : Finset κ :=
  Finset.univ.filter (fun b => a ≠ b ∧ ¬ Disjoint (support a) (support b))

private theorem mem_overlappingChecks (a b : κ) :
    b ∈ overlappingChecks support a ↔ a ≠ b ∧ ¬ Disjoint (support a) (support b) := by
  simp [overlappingChecks]

private theorem overlappingChecks_card_le (w d : ℕ) (hweight : ∀ a, (support a).card ≤ w)
    (hdegree : ∀ p, (checksContaining support p).card ≤ d) (a : κ) :
    (overlappingChecks support a).card ≤ w * d := by
  have hsub : overlappingChecks support a ⊆ (support a).biUnion (checksContaining support) := by
    intro b hb
    obtain ⟨p, ha, hp⟩ := Finset.not_disjoint_iff.mp ((mem_overlappingChecks support a b).mp hb).2
    exact Finset.mem_biUnion.mpr ⟨p, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩⟩
  calc
    _ ≤ ((support a).biUnion (checksContaining support)).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ support a, (checksContaining support p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ support a, d := Finset.sum_le_sum fun p _ => hdegree p
    _ = (support a).card * d := by simp
    _ ≤ w * d := Nat.mul_le_mul_right _ (hweight a)

private theorem exists_checkColoring_on (m : ℕ) (hm : ∀ a, (overlappingChecks support a).card ≤ m)
    (s : Finset κ) :
    ∃ c : κ → Fin (m + 1), ∀ a ∈ s, ∀ b ∈ s, b ∈ overlappingChecks support a → c a ≠ c b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let used := (s ∩ overlappingChecks support a).image c
    have hused : used.card ≤ m := calc
      _ ≤ (s ∩ overlappingChecks support a).card := Finset.card_image_le
      _ ≤ (overlappingChecks support a).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ m := hm a
    have hlt : used.card < (Finset.univ : Finset (Fin (m + 1))).card := by simpa using Nat.lt_succ_of_le hused
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update c a j, ?_⟩
    have hnew (b : κ) (hb : b ∈ s) (hab : b ∈ overlappingChecks support a) :
        Function.update c a j a ≠ Function.update c a j b := by
      have hba : b ≠ a := fun e => ha (e ▸ hb)
      rw [Function.update_self, Function.update_of_ne hba]
      intro h
      exact hj (Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨hb, hab⟩, h.symm⟩)
    intro b hb e he hbe
    rcases Finset.mem_insert.mp hb with hba | hbS
    · subst b
      have hne := ((mem_overlappingChecks support a e).mp hbe).1
      exact hnew e ((Finset.mem_insert.mp he).resolve_left hne.symm) hbe
    · have hba : b ≠ a := fun h => ha (h ▸ hbS)
      rcases Finset.mem_insert.mp he with hea | heS
      · subst e
        have hne := (mem_overlappingChecks support b a).mp hbe
        have hab : b ∈ overlappingChecks support a :=
          (mem_overlappingChecks support a b).mpr ⟨hne.1.symm, fun hd => hne.2 hd.symm⟩
        exact (hnew b hbS hab).symm
      · have hea : e ≠ a := fun h => ha (h ▸ heS)
        simpa only [Function.update_of_ne hba, Function.update_of_ne hea] using hc b hbS e heS hbe

/-- A bounded support and incidence degree give at most `w * d + 1` colors. -/
theorem exists_checkColoring (w d : ℕ) (hweight : ∀ a, (support a).card ≤ w)
    (hdegree : ∀ p, (checksContaining support p).card ≤ d) :
    ∃ c : κ → Fin (w * d + 1), ∀ a b, a ≠ b → c a = c b → Disjoint (support a) (support b) := by
  obtain ⟨c, hc⟩ := exists_checkColoring_on support (w * d) (overlappingChecks_card_le support w d hweight hdegree)
    Finset.univ
  refine ⟨c, fun a b hab heq => ?_⟩
  by_contra h
  exact hc a (Finset.mem_univ a) b (Finset.mem_univ b) ((mem_overlappingChecks support a b).mpr ⟨hab, h⟩) heq

end SupportColoring

section Native

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

def nativeCheckSupport : NativeSyndromeSites E D C F G → Finset (Face A B G) :=
  Sum.elim (fun a => hammingSupport (parityCheckRow (nativeZChecks L R H J KA) a))
    (fun a => hammingSupport (parityCheckRow (nativeXChecks L R H J KB) a))

theorem nativeCheckSupport_card_le (a : NativeSyndromeSites E D C F G) :
    (nativeCheckSupport L R H J KA KB a).card ≤ Fintype.card A * Fintype.card B := by
  rcases a with ⟨i, e, d, g⟩ | ⟨i, c, f, g⟩
  · change HammingWeight (parityCheckRow (nativeZChecks L R H J KA) (i, e, d, g)) ≤ _
    rw [nativeZChecks_row]
    apply cornerCheck_weight_le
  · change HammingWeight (parityCheckRow (nativeXChecks L R H J KB) (i, c, f, g)) ≤ _
    rw [nativeXChecks_row]
    apply cornerCheck_weight_le

theorem nativeChecksContaining_card_le (p : Face A B G) :
    (checksContaining (nativeCheckSupport L R H J KA KB) p).card ≤
      2 * Fintype.card E * Fintype.card D + 2 * Fintype.card C * Fintype.card F := by
  let S := hammingSupport (fun a => parityCheckRow (nativeZChecks L R H J KA) a p)
  let T := hammingSupport (fun a => parityCheckRow (nativeXChecks L R H J KB) a p)
  have he : checksContaining (nativeCheckSupport L R H J KA KB) p = S.disjSum T := by
    ext a
    cases a <;> simp [checksContaining, nativeCheckSupport, S, T, hammingSupport]
  rw [he, Finset.card_disjSum]
  exact Nat.add_le_add (nativeZChecks_degree_le L R H J KA p) (nativeXChecks_degree_le L R H J KB p)

/-- The original X and Z checks admit a constant number of disjoint batches. -/
theorem exists_nativeCheckColoring :
    let w := Fintype.card A * Fintype.card B
    let d := 2 * Fintype.card E * Fintype.card D + 2 * Fintype.card C * Fintype.card F
    ∃ c : NativeSyndromeSites E D C F G → Fin (w * d + 1), ∀ a b, a ≠ b → c a = c b →
      Disjoint (nativeCheckSupport L R H J KA KB a) (nativeCheckSupport L R H J KA KB b) :=
  exists_checkColoring _ _ _ (nativeCheckSupport_card_le L R H J KA KB) (nativeChecksContaining_card_le L R H J KA KB)

end Native

end

end QLDPCEncoding
