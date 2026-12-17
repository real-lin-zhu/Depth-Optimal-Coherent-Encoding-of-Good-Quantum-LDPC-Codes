import QLDPCEncoding.GroupedColumns
import QLDPCEncoding.IndexedLookup

namespace QLDPCEncoding.InverseListing
open BitListing TailProjection AdditiveFFT

variable {r n d m : ℕ}

def gatherBits (w : ℕ) (data : Vector (Vector Bit n) r)
    (requests : Fin d → Fin r × Fin n) : Counted (Option (Vector Bit d)) := do
  let sources := (List.finRange (r*n)).map fun i =>
    let p := finProdFinEquiv.symm i
    (data[p.1][p.2],i.val)
  let keys := (List.finRange d).map fun i => (finProdFinEquiv (requests i)).val
  let z ← fetch w keys sources
  let v := z.bind fun xs => if h : xs.length = d then
    some (Vector.mk xs.toArray (by simpa using h)) else none
  (⟨v,(r*n+d)*(6*w+6)⟩ : Counted _)

def gatherBudget (w d s : ℕ) := fetchBudget w (d+s)+(s+d)*(6*w+6)

theorem gatherBits_spec (w : ℕ) (data : Vector (Vector Bit n) r)
    (requests : Fin d → Fin r × Fin n) :
    let out := gatherBits w data requests
    out.value = some (Vector.ofFn fun i => data[(requests i).1][(requests i).2]) ∧
    out.work ≤ gatherBudget w d (r*n) := by
  let readAt := fun p : Fin r × Fin n => data[p.1][p.2]
  let f := fun j : ℕ => if h : j < r*n then readAt (finProdFinEquiv.symm ⟨j,h⟩) else 0
  let addr := fun i => (finProdFinEquiv (requests i)).val
  let src := (List.finRange (r*n)).map fun i => (readAt (finProdFinEquiv.symm i),i.val)
  have hf (i : Fin (r*n)) : f i.val = readAt (finProdFinEquiv.symm i) := by
    simp [f]
  obtain ⟨eq,cost⟩ := fetch_spec w f ((List.finRange d).map addr) src (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (hf i).symm) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map.mpr ⟨finProdFinEquiv (requests i),by simp,Prod.ext (hf _).symm rfl⟩)
  have hfa : f ∘ addr = fun i => readAt (requests i) := by
    funext i
    simp only [Function.comp_apply,addr,hf,Equiv.symm_apply_apply]
  simp only [src,List.length_map,List.length_finRange] at cost
  intro out
  refine ⟨?_,Nat.add_le_add_right cost _⟩
  unfold out gatherBits
  simp only [Counted.bind_value]
  rw [eq,List.map_map,hfa]
  simp [List.finRange,List.map_ofFn,readAt,Function.comp_def]

end QLDPCEncoding.InverseListing
