import QLDPCEncoding.LabelArithmetic

namespace QLDPCEncoding.AdditiveFFT
open BitListing

/-- Assign ordinals in list order and resolve all requests by sorted joins. -/
def labelLookup (w : ℕ) (names requests : List ℕ) : Counted (Option (List ℕ)) :=
  let z := fetch w requests (names.zipIdx.map Prod.swap)
  ⟨z.value,(names.length+requests.length)*(4*w+4)+z.work⟩

def labelBudget (w a b : ℕ) := (a+b)*(4*w+4)+fetchBudget w (b+a)

variable {X : Type} [DecidableEq X] (o : VisitOrder X) (key : X ↪ ℕ)

theorem labelLookup_spec (w : ℕ) (requests : List X) :
    let z := labelLookup w (o.items.map key) (requests.map key)
    z.value = some (requests.map (WireOrder.labels o).code) ∧
    z.work ≤ labelBudget w o.items.length requests.length := by
  let f := Function.extend key (WireOrder.labels o).code (fun _ => 0)
  have hf (x : X) : f (key x) = (WireOrder.labels o).code x :=
    key.injective.extend_apply _ _ x
  let table := (o.items.map key).zipIdx.map Prod.swap
  have ht : table = o.items.map (fun x => ((WireOrder.labels o).code x,key x)) := by
    apply List.ext_getElem
    · simp [table]
    intro i hi hj
    have h : i < o.items.length := by simpa using hj
    simp only [table,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,Prod.swap]
    exact Prod.ext (List.get_idxOf o.unique ⟨i,h⟩).symm rfl
  obtain ⟨hv,hw⟩ := fetch_spec w f (requests.map key) table (by
    rw [ht]
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact (hf x).symm) (by
    rw [ht]
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
    rw [hf]
    exact List.mem_map_of_mem (o.all x))
  have hl : table.length = o.items.length := by simp [table]
  rw [hl,List.length_map] at hw
  rw [List.map_map] at hv
  have he : f ∘ key = (WireOrder.labels o).code := funext hf
  rw [he] at hv
  exact ⟨hv,by
    unfold labelLookup labelBudget
    simp only [List.length_map]
    exact Nat.add_le_add_left hw _⟩

end QLDPCEncoding.AdditiveFFT
