import QLDPCEncoding.BatchLookup

namespace QLDPCEncoding.PrefixAllocation
variable {K I J M : Type} [DecidableEq K] {W : K → Type} {n m : ℕ}

def batchGates (w : ℕ) (sizes : K → ℕ) (key : K ↪ ℕ) (roots : List K)
    (msize : ℕ) (gates : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    Counted (Option (List (ℕ × ℕ))) := do
  let cs ← locate w (withBoundary sizes msize) (withKeys key) (none :: roots.map some)
    (gates.map Prod.fst)
  let ts ← locate w (withBoundary sizes msize) (withKeys key) (none :: roots.map some)
    (gates.map Prod.snd)
  (⟨Option.map₂ List.zip cs ts,(gates.length + roots.length)*(8*w+8)⟩ : Counted _)

def gateBudget (w r g : ℕ) :=
  2*locateBudget w (r+1) g + (g+r)*(8*w+8)

def ends {X Y : Type} (f : X → Y) (g : CNOT X) := (f g.control,f g.target)

theorem batchGates_spec [DecidableEq M] [DecidableEq I] [DecidableEq J]
    [∀ i, DecidableEq (W i)]
    (w : ℕ) (sizes : K → ℕ) (key : K ↪ ℕ)
    (ord : ∀ k, W k ≃ Fin (sizes k)) (roots : List K)
    (hn : roots.Nodup) (ha : ∀ i, i ∈ roots) (h : total sizes roots ≤ n)
    (e : I ⊕ J ↪ M) (num : M → Fin m) {T : Bits I →ₗ[Bit] Bits J}
    (A : CleanAddition T (Σ k, W k)) :
    let z := batchGates w sizes key roots m
      (A.layers.flatten.map (ends (name key sizes ord e num)))
    let P := (TableStep.reserve e (reserve sizes ord roots ha h) A).program
    z.value = some (P.layers.flatten.map (ends (addr num))) ∧
    z.work ≤ gateBudget w roots.length A.layers.flatten.length := by
  obtain ⟨c,hc⟩ := names_spec w sizes key ord roots hn ha h e num
    (A.layers.flatten.map CNOT.control)
  obtain ⟨t,ht⟩ := names_spec w sizes key ord roots hn ha h e num
    (A.layers.flatten.map CNOT.target)
  simp only [List.map_map,List.length_map,Function.comp_def] at c hc t ht
  simp only [batchGates,Counted.bind_value,Counted.bind_work,List.map_map,List.length_map,
    Function.comp_def,ends,c,t]
  constructor
  · change _ = some ((CNOT.embedLayers (TableStep.layout e (reserve sizes ord roots ha h))
      A.layers).flatten.map _)
    rw [CNOT.flatten_embedLayers,List.map_map]
    generalize A.layers.flatten = gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      let f := addr num ∘ TableStep.layout e (reserve sizes ord roots ha h)
      exact congrArg (Option.map (List.cons (ends f g))) ih
  · rw [gateBudget,two_mul,Nat.add_assoc]
    exact Nat.add_le_add hc (Nat.add_le_add_right ht _)

end QLDPCEncoding.PrefixAllocation
