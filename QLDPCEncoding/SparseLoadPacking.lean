import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

/-!
# Packing sparse loads into a small union of pieces

Greedy binning keeps the output load within one piece of the average.
Assigning each sparse load to one union of bins gives the cut witness.
-/

namespace QLDPCEncoding

variable {Piece Load : Type*} [DecidableEq Piece]

def binWeight {L : ℕ} (pieces : Finset Piece) (weight : Piece → ℕ)
    (assign : Piece → Fin L) (b : Fin L) : ℕ :=
  ∑ p ∈ pieces, if assign p = b then weight p else 0

private theorem sum_binWeight {L : ℕ} (pieces : Finset Piece) (weight : Piece → ℕ)
    (assign : Piece → Fin L) :
    (∑ b : Fin L, binWeight pieces weight assign b) = ∑ p ∈ pieces, weight p := by
  simp only [binWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (assign p)]
  · simp
  · intro b _ hb
    exact if_neg (Ne.symm hb)
  · simp

/-- Pieces of weight at most `s` fit in bins of weight at most `q/L+s`. -/
theorem exists_balanced_bins (pieces : Finset Piece) (weight : Piece → ℕ) {L q s : ℕ}
    (hL : 0 < L) (hw : ∀ p ∈ pieces, weight p ≤ s)
    (hq : (∑ p ∈ pieces, weight p) ≤ q) :
    ∃ assign : Piece → Fin L, ∀ b, binWeight pieces weight assign b ≤ q / L + s := by
  induction pieces using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hL⟩, fun _ => by simp [binWeight]⟩
  | @insert p tail hn ih =>
    have htail : (∑ x ∈ tail, weight x) ≤ q := by
      rw [Finset.sum_insert hn] at hq
      omega
    obtain ⟨assign, ha⟩ := ih (fun x hx => hw x (Finset.mem_insert_of_mem hx)) htail
    have hlight : ∃ b, binWeight tail weight assign b ≤ q / L := by
      by_contra! hb
      have hs : L * (q / L + 1) ≤ ∑ b : Fin L, binWeight tail weight assign b := by
        have hh : (∑ _b : Fin L, (q / L + 1)) ≤ ∑ b : Fin L, binWeight tail weight assign b :=
          Finset.sum_le_sum (fun b _ => Nat.succ_le_of_lt (hb b))
        simpa [nsmul_eq_mul] using hh
      rw [sum_binWeight, Nat.mul_add, Nat.mul_one] at hs
      have hmod := Nat.mod_lt q hL
      have hdiv := Nat.mod_add_div q L
      omega
    obtain ⟨b₀, hb₀⟩ := hlight
    let enlarged := Function.update assign p b₀
    refine ⟨enlarged, fun b => ?_⟩
    have he : binWeight (insert p tail) weight enlarged b =
        (if b₀ = b then weight p else 0) + binWeight tail weight assign b := by
      rw [binWeight, Finset.sum_insert hn]
      simp only [enlarged, Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hne : x ≠ p := fun h => hn (h ▸ hx)
      simp only [Function.update_of_ne hne]
    rw [he]
    by_cases h : b₀ = b
    · refine (if_pos h ▸ ?_)
      have hwp := hw p (Finset.mem_insert_self _ _)
      rw [← h]
      omega
    · rw [if_neg h, zero_add]
      exact ha b

variable [Fintype Load]

/-- Some union of `v` bins captures at least the average count of
loads that can fit in such a union. -/
theorem exists_capturing_bins {L v : ℕ} (supportBins : Load → Finset (Fin L)) (hv : v ≤ L)
    (hsupp : ∀ load, (supportBins load).card ≤ v) :
    ∃ chosen : Finset (Fin L), chosen.card = v ∧
      (Fintype.card Load) ⌈/⌉ (L.choose v) ≤
        (Finset.univ.filter fun load => supportBins load ⊆ chosen).card := by
  classical
  let candidates := (Finset.univ : Finset (Fin L)).powersetCard v
  have hex (load : Load) : ∃ b ∈ candidates, supportBins load ⊆ b := by
    obtain ⟨b, hsub, _, hc⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ _) (hsupp load) (by simpa using hv)
    exact ⟨b, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hsub⟩
  choose pad hpad hcontains using hex
  let assigned (b : Finset (Fin L)) : ℕ := ∑ load : Load, if pad load = b then 1 else 0
  have hnonempty : candidates.Nonempty := by
    simpa [candidates, Finset.nonempty_iff_ne_empty] using Nat.not_lt.mpr hv
  obtain ⟨b, hb, hmax⟩ := candidates.exists_max_image assigned hnonempty
  have hc := (Finset.mem_powersetCard.mp hb).2
  refine ⟨b, hc, ?_⟩
  apply (ceilDiv_le_iff_le_mul (Nat.choose_pos hv)).mpr
  have hcount : (∑ b' ∈ candidates, assigned b') = Fintype.card Load := by
    simp only [assigned]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _load : Load, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro load _
        rw [Finset.sum_eq_single (pad load)]
        · simp
        · intro bin _ hbin
          exact if_neg (Ne.symm hbin)
        · exact fun h => (h (hpad load)).elim
      _ = _ := by simp
  have hmax' : (∑ b' ∈ candidates, assigned b') ≤ L.choose v * assigned b := by
    calc
      _ ≤ ∑ _b' ∈ candidates, assigned b := Finset.sum_le_sum hmax
      _ = _ := by simp [candidates, Finset.card_powersetCard]
  have hcaptured : assigned b ≤
      (Finset.univ.filter fun load => supportBins load ⊆ b).card := by
    rw [Finset.card_filter]
    unfold assigned
    apply Finset.sum_le_sum
    intro load _
    by_cases hl : pad load = b
    · simp [hl, hl ▸ hcontains load]
    · simp [hl]
  exact (hcount ▸ hmax').trans (Nat.mul_le_mul_left _ hcaptured)

/-- A union of `v` bins contains at least the stated fraction of full
loads, while keeping its total output weight bounded. -/
theorem pack_sparse_loads (pieces : Finset Piece) (weight : Piece → ℕ)
    (supportPieces : Load → Finset Piece) {L v q s : ℕ} (hL : 0 < L) (hv : v ≤ L)
    (hw : ∀ p ∈ pieces, weight p ≤ s)
    (hq : (∑ p ∈ pieces, weight p) ≤ q)
    (hsupp : ∀ load, (supportPieces load).card ≤ v) :
    ∃ (assign : Piece → Fin L) (chosen : Finset (Fin L)), chosen.card = v ∧
      (∑ b ∈ chosen, binWeight pieces weight assign b) ≤ v * (q / L + s) ∧
      (Fintype.card Load) ⌈/⌉ (L.choose v) ≤
        (Finset.univ.filter fun load => (supportPieces load).image assign ⊆ chosen).card := by
  classical
  obtain ⟨assign, ha⟩ := exists_balanced_bins pieces weight hL hw hq
  obtain ⟨chosen, hcard, hcaptures⟩ := exists_capturing_bins
    (fun load => (supportPieces load).image assign) hv (fun load => Finset.card_image_le.trans (hsupp load))
  refine ⟨assign, chosen, hcard, ?_, hcaptures⟩
  calc
    _ ≤ ∑ _i ∈ chosen, (q / L + s) := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by simp [hcard]

end QLDPCEncoding
