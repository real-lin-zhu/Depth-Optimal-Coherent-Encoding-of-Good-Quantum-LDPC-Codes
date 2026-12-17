import QLDPCEncoding.PrefixAllocation
import QLDPCEncoding.IndexedLookup

namespace QLDPCEncoding.PrefixAllocation
open BitListing
variable {K : Type} [DecidableEq K] {W : K → Type} {n : ℕ}

/-- Resolve a stream of root IDs and local wire numbers, retaining repeated requests. -/
def locate (w : ℕ) (sizes : K → ℕ) (key : K → ℕ) (roots : List K)
    (requests : List (ℕ × ℕ)) : Counted (Option (List ℕ)) := do
  let table ← starts sizes 0 roots
  let offsets ← fetch w (requests.map Prod.fst) (table.map fun r => (r.2,key r.1))
  (⟨offsets.map (fun xs => List.zipWith (· + ·) xs (requests.map Prod.snd)),
    (roots.length + requests.length)*(6*w+6)⟩ : Counted _)

def locateBudget (w r a : ℕ) :=
  1+4*r + (fetchBudget w (a+r) + (r+a)*(6*w+6))

theorem locate_spec (w : ℕ) (sizes : K → ℕ) (key : K ↪ ℕ)
    (ord : ∀ k, W k ≃ Fin (sizes k)) (roots : List K)
    (hn : roots.Nodup) (ha : ∀ i, i ∈ roots) (h : total sizes roots ≤ n)
    (xs : List (Σ k, W k)) :
    let z := locate w sizes key roots (xs.map fun p => (key p.1,(ord p.1 p.2).val))
    z.value = some (xs.map fun p => (reserve sizes ord roots ha h p).val) ∧
    z.work ≤ locateBudget w roots.length xs.length := by
  let f := Function.extend key (fun k => offset sizes k roots) (fun _ => 0)
  have hf (k : K) : f (key k) = offset sizes k roots := key.injective.extend_apply _ _ _
  let table := roots.map (fun k => (offset sizes k roots,key k))
  obtain ⟨a,b⟩ := fetch_spec w f (xs.map fun p => key p.1) table (by
    intro y hy
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    exact (hf _).symm) (by
    intro k hk
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hk
    rw [hf]
    exact List.mem_map.mpr ⟨p.1,ha _,rfl⟩)
  obtain ⟨e,d⟩ := starts_spec sizes roots 0 hn
  simp only [table,List.length_map] at b
  simp only [table] at a
  simp only [locate,Counted.bind_value,Counted.bind_work,e,d,List.map_map,
    Function.comp_def,zero_add,a,List.length_map,Option.map_some,hf]
  refine ⟨congrArg some ?_,b |> fun hb => Nat.add_le_add_left (Nat.add_le_add_right hb _) _⟩
  clear a b
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]; rfl

end QLDPCEncoding.PrefixAllocation
