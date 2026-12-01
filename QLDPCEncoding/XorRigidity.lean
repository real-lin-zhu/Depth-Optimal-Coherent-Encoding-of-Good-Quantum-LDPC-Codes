import QLDPCEncoding.CutRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Edit counts for disjoint batches of sparse loads

Each batch produces a cut-kernel word supported on its own load
indices. Outside the retained output coordinates its true parity
word comes from edited entries. Bounded load incidence limits the
number of batches to which an entry can contribute.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {I O J K : Type} [Fintype I] [Fintype O] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq J] [DecidableEq K]

def editedEntries (E : Bits I →ₗ[Bit] Bits O) : Finset (O × I) :=
  Finset.univ.filter fun p => E (Pi.single p.2 1) p.1 ≠ 0

def incidentEdits (E : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I) (batch : Finset J) : Finset (O × I) := by
  classical
  exact (editedEntries E).filter fun p => ∃ j ∈ batch, W (Pi.single j 1) p.2 ≠ 0

private theorem scaled_basisWord {K : Type} [DecidableEq K] (j : K) (c : Bit) :
    Pi.single j c = c • (Pi.single j (1 : Bit) : Bits K) := by
  funext i
  by_cases h : i = j <;> simp [h]

private theorem active_input_has_load (W : Bits J →ₗ[Bit] Bits I) (batch : Finset J)
    (z : Bits J) (hz : ∀ j ∉ batch, z j = 0) (i : I) (hi : W z i ≠ 0) :
    ∃ j ∈ batch, W (Pi.single j 1) i ≠ 0 := by
  classical
  by_contra! h
  have hterm (j : J) : W (Pi.single j (z j)) i = 0 := by
    rw [scaled_basisWord, map_smul, Pi.smul_apply]
    by_cases hj : j ∈ batch
    · rw [h j hj, smul_zero]
    · rw [hz j hj, zero_smul]
  rw [← word_eq_sum_single z, map_sum, Finset.sum_apply] at hi
  exact hi (by simp only [hterm, Finset.sum_const_zero])

private theorem edited_output_has_entry (E : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I) (batch : Finset J)
    (z : Bits J) (hz : ∀ j ∉ batch, z j = 0) (o : O) (ho : E (W z) o ≠ 0) :
    o ∈ (incidentEdits E W batch).image Prod.fst := by
  classical
  by_contra hn
  have hterm (i : I) : E (Pi.single i (W z i)) o = 0 := by
    rw [scaled_basisWord, map_smul, Pi.smul_apply]
    by_cases hi : W z i = 0
    · rw [hi, zero_smul]
    · have he : E (Pi.single i 1) o = 0 := by
        by_contra he
        apply hn
        refine Finset.mem_image.mpr ⟨(o, i), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
          active_input_has_load W batch z hz i hi⟩
      rw [he, smul_zero]
  let x := W z
  change E x o ≠ 0 at ho
  rw [← word_eq_sum_single x, map_sum, Finset.sum_apply] at ho
  exact ho (by simp only [x, hterm, Finset.sum_const_zero])

/-- Each full batch must use this many edited entries to preserve
the systematic distance outside the cut. -/
theorem incidentEdits_card_ge (B E : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (u : Finset I) (v : Finset O) (batch : Finset J) (p d : ℕ)
    (hload : ∀ j ∈ batch, ∀ i ∉ u, W (Pi.single j 1) i = 0)
    (hrank : cutRank B u v ≤ p) (hbatch : p < batch.card)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight ((B + E) (W z))) :
    d - v.card - p - 1 ≤ (incidentEdits E W batch).card := by
  classical
  obtain ⟨z, hn, hw, hz, hzero⟩ := supported_short_word_of_cut B W u v batch p hload hrank hbatch
  have hsub : hammingSupport ((B + E) (W z)) ⊆ v ∪ (incidentEdits E W batch).image Prod.fst := by
    intro o ho
    by_cases hv : o ∈ v
    · exact Finset.mem_union_left _ hv
    · have he : E (W z) o ≠ 0 := by
        simpa [hammingSupport, LinearMap.add_apply, Pi.add_apply, hzero o hv] using ho
      exact Finset.mem_union_right _ (edited_output_has_entry E W batch z hz o he)
  have hcard : HammingWeight ((B + E) (W z)) ≤ v.card + (incidentEdits E W batch).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hdist := hd z hn
  omega

private theorem card_incident_batches_le (W : Bits J →ₗ[Bit] Bits I) (batch : K → Finset J)
    (hdis : ∀ a b : K, a ≠ b → Disjoint (batch a) (batch b)) (i : I) :
    (Finset.univ.filter fun k => ∃ j ∈ batch k, W (Pi.single j 1) i ≠ 0).card ≤
      (Finset.univ.filter fun j => W (Pi.single j 1) i ≠ 0).card := by
  classical
  let active := Finset.univ.filter fun k => ∃ j ∈ batch k, W (Pi.single j 1) i ≠ 0
  let loads := Finset.univ.filter fun j => W (Pi.single j 1) i ≠ 0
  let witness (k : K) (hk : k ∈ active) := Classical.choose (Finset.mem_filter.mp hk).2
  have hspec (k : K) (hk : k ∈ active) := Classical.choose_spec (Finset.mem_filter.mp hk).2
  change active.card ≤ loads.card
  by_cases hactive : active.Nonempty
  · obtain ⟨base, hbase⟩ := hactive
    let selected (k : K) := if hk : k ∈ active then witness k hk else witness base hbase
    have hselect (k : K) (hk : k ∈ active) : selected k = witness k hk := dif_pos hk
    apply Finset.card_le_card_of_injOn selected
    · intro k hk
      rw [hselect k hk]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec k hk).2⟩
    · intro a ha b hb he
      rw [hselect a ha, hselect b hb] at he
      by_contra hn
      have hm : witness a ha ∈ batch b := by
        rw [he]
        exact (hspec b hb).1
      exact (Finset.disjoint_left.mp (hdis a b hn)) (hspec a ha).1 hm
  · simp [Finset.not_nonempty_iff_eq_empty.mp hactive]

/-- The finite edit budget after charging each edited entry to the
disjoint batches that can use its input coordinate. -/
theorem rigidity_edit_budget_of_batches
    (B E : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (u : Finset I) (v : Finset O) (batch : K → Finset J) (p d μ : ℕ)
    (hload : ∀ k j, j ∈ batch k → ∀ i ∉ u, W (Pi.single j 1) i = 0)
    (hrank : cutRank B u v ≤ p) (hbatch : ∀ k, p < (batch k).card)
    (hdis : ∀ a b : K, a ≠ b → Disjoint (batch a) (batch b))
    (hμ : ∀ i, (Finset.univ.filter fun j => W (Pi.single j 1) i ≠ 0).card ≤ μ)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight ((B + E) (W z))) :
    Fintype.card K * (d - v.card - p - 1) ≤ μ * (editedEntries E).card := by
  classical
  calc
    _ = ∑ _k : K, (d - v.card - p - 1) := by simp [nsmul_eq_mul]
    _ ≤ ∑ k : K, (incidentEdits E W (batch k)).card :=
      Finset.sum_le_sum fun k _ => incidentEdits_card_ge B E W u v (batch k) p d (hload k) hrank (hbatch k) hd
    _ = ∑ e ∈ editedEntries E, (Finset.univ.filter fun k => ∃ j ∈ batch k, W (Pi.single j 1) e.2 ≠ 0).card := by
      simp only [incidentEdits, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _e ∈ editedEntries E, μ := Finset.sum_le_sum fun e _ =>
      (card_incident_batches_le W batch hdis e.2).trans (hμ e.2)
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

private theorem exists_disjoint_full_batches (loads : Finset J) (size : ℕ) (hs : 0 < size) :
    ∃ batch : Fin (loads.card / size) → Finset J,
      (∀ k, batch k ⊆ loads) ∧ (∀ k, (batch k).card = size) ∧
      ∀ a b, a ≠ b → Disjoint (batch a) (batch b) := by
  classical
  let e : Fin loads.card ≃ loads := (Fintype.equivFinOfCardEq (Fintype.card_coe loads)).symm
  let address (k : Fin (loads.card / size)) (j : Fin size) : Fin loads.card :=
    ⟨size * k.val + j.val, by
      have h := (Nat.mul_le_mul_left size (Nat.succ_le_of_lt k.isLt)).trans
        (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self loads.card size)
      rw [Nat.mul_succ] at h
      exact (Nat.add_lt_add_left j.isLt _).trans_le h⟩
  let vertex (k : Fin (loads.card / size)) (j : Fin size) : J := (e (address k j)).val
  let batch (k : Fin (loads.card / size)) := Finset.univ.image (vertex k)
  have hk (k : Fin (loads.card / size)) (j : Fin size) :
      (address k j).val / size = k.val := by
    change (size * k.val + j.val) / size = k.val
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  refine ⟨batch, ?_, ?_, ?_⟩
  · intro k j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact (e (address k a)).property
  · intro k
    have hinj : Function.Injective (vertex k) := by
      intro a b hab
      have he := congrArg Fin.val (e.injective (Subtype.ext hab))
      apply Fin.ext
      exact Nat.add_left_cancel he
    rw [show batch k = Finset.univ.image (vertex k) from rfl,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro j ha hb
    obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, hb'⟩ := Finset.mem_image.mp hb
    have hAddress : address a a' = address b b' := e.injective (Subtype.ext (ha'.trans hb'.symm))
    have hDiv := congrArg (fun p : Fin loads.card => p.val / size) hAddress
    rw [hk, hk] at hDiv
    exact hab (Fin.ext hDiv)

/-- Full batches of `p+1` captured loads give the floor factor in the
manuscript's edit-incidence inequality. -/
theorem rigidity_edit_budget
    (B E : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (u : Finset I) (v : Finset O) (loads : Finset J) (p d μ : ℕ)
    (hload : ∀ j ∈ loads, ∀ i ∉ u, W (Pi.single j 1) i = 0)
    (hrank : cutRank B u v ≤ p)
    (hμ : ∀ i, (Finset.univ.filter fun j => W (Pi.single j 1) i ≠ 0).card ≤ μ)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight ((B + E) (W z))) :
    (loads.card / (p + 1)) * (d - v.card - p - 1) ≤ μ * (editedEntries E).card := by
  obtain ⟨batch, hsub, hcard, hdis⟩ := exists_disjoint_full_batches loads (p + 1) (Nat.succ_pos p)
  have h := rigidity_edit_budget_of_batches B E W u v batch p d μ (fun k j hj => hload j (hsub k hj)) hrank
    (fun k => (hcard k).symm ▸ Nat.lt_succ_self p) hdis hμ hd
  simpa only [Fintype.card_fin] using h

end

end QLDPCEncoding
