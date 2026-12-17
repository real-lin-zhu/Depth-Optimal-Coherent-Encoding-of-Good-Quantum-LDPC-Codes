import QLDPCEncoding.PackedSeed
import QLDPCEncoding.SeedDuplicates
import QLDPCEncoding.SeedLookup

namespace QLDPCEncoding.FreeSeed.Arithmetic
open SeedEnumeration

def candidates (s : ℕ) (v xs : List Record) : Counted (List Record) :=
  let rows := Counted.scan xs fun x => Counted.scan v (packedScan s x)
  ⟨xs ++ rows.value.flatten, rows.work⟩

def round (s : ℕ) (v xs : List Record) : Counted (List Record) := do
  let ys ← candidates s v xs
  removeDuplicates ys

theorem round_value (s : ℕ) (v xs : List Record) :
    (round s v xs).value = expand s v xs := by
  simp only [round,Counted.bind_value,removeDuplicates_value,candidates,Counted.scan_value,
    packedScan_value,expand,List.flatMap_def]

theorem candidates_length (s : ℕ) (v xs : List Record) :
    (candidates s v xs).value.length = xs.length*(1+v.length) := by
  simp [candidates,Counted.scan_value,List.length_flatten,Function.comp_def,List.map_const',
    Nat.mul_add]

theorem candidates_work {s : ℕ} (hs : 1 ≤ s) (v xs : List Record) :
    let h := Nat.log 2 (Fintype.card (seed s))+2
    (candidates s v xs).work ≤ xs.length*(v.length*scanBudget h) := by
  intro h
  exact Counted.scan_work_le _ _ _ fun x _ =>
    Counted.scan_work_le _ _ _ fun y _ => packedScan_work s hs x y

def roundBudget (n r h : ℕ) :=
  let b := n*(1+r)
  n*(r*scanBudget h) + (b*(b*(9*h+1)+2)+1)

variable {s : ℕ} [DecidableEq (seed s)]

theorem round_work (hs : 1 ≤ s) (v xs : List (seed s)) (hn : xs.Nodup) :
    let n := Fintype.card (seed s)
    let h := Nat.log 2 n + 2
    (round s (v.map code) (xs.map code)).work ≤ roundBudget n v.length h := by
  intro n h
  let ys := (candidates s (v.map code) (xs.map code)).value
  have hl : xs.length ≤ n := by
    simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_univ xs.toFinset
  have hb : ys.length ≤ n*(1+v.length) := by
    unfold ys
    rw [candidates_length,List.length_map,List.length_map]
    gcongr
  have he : ys.dedup = (step v xs).map code := by
    rw [← expand_correct,← round_value,round,Counted.bind_value,removeDuplicates_value]
  have hw : (words s).length ≤ h := by
    unfold h n
    have := length_words s
    have := size s hs
    omega
  have hy : ∀ x ∈ ys, x.length ≤ 9*h := by
    intro x hx
    have hh := List.mem_dedup.mpr hx
    rw [he] at hh
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hh
    rw [code,length_pack]
    gcongr
  rw [round,Counted.bind_work]
  apply (Nat.add_le_add (candidates_work hs _ _) (removeDuplicates_work ys _ hy)).trans
  rw [List.length_map,List.length_map]
  dsimp only [roundBudget]
  change xs.length*(v.length*scanBudget h) + _ ≤ _
  gcongr

end QLDPCEncoding.FreeSeed.Arithmetic
