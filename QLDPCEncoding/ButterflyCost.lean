import QLDPCEncoding.ListedFFT

namespace QLDPCEncoding.AdditiveFFT.BinaryField
open ButterflyCircuit
variable {s : ℕ} [NeZero s] {B : Type}

def matrixBudget (s : ℕ) :=
  2*2^s*(2*productCost s+4*s) + s + (2^s+2)*productCost s

/-- Rebuild the columns even for a single bit query. This permits a
linear dependence on the batch size without a batch-indexed cache. -/
def query (u : Word s) (hs : 0 < s) (l : List (Coordinates s))
    (b x : Coordinates s) (i j : Fin s) : Counted Bool := do
  let cols ← constants u hs l b x
  return decide ((cols[j.val]?.getD (Vector.replicate s 0))[i.val] ≠ 0)

omit [NeZero s] in
theorem query_value (u : Word s) (hs : 0 < s) (l : List (Coordinates s))
    (b x : Coordinates s) (i j : Fin s) :
    (query u hs l b x i j).value =
      decide (multiplier u (evalFactor u hs l b x) i j ≠ 0) := by
  simp [query,constants_value,j.isLt]

private theorem select {α : Type} (xs : List α) (p : α → Counted Bool) :
    ((Counted.scan xs fun x => (fun v => Option.guard (fun _ => v) x) <$> p x).value.filterMap id)
      = xs.filter (fun x => (p x).value) := by
  rw [Counted.scan_value,List.filterMap_map]
  exact congrFun (List.filterMap_eq_filter (p := fun x => (p x).value)) xs

variable (u : Word s) (hs : 0 < s) (l : List (Coordinates s)) (b : Coordinates s)
    (bs : List B) (a : B → Coordinates s)

def buildDiagonal (k : Fin s) : Counted (List (CNOT (Wire B (Fin s)))) := do
  let cells ← Counted.scan (bs ×ˢ List.finRange s) fun p => do
    let hit ← query u hs l b (a p.1) p.2 (p.2+k)
    return Option.guard (fun _ => hit) p
  return (cells.filterMap id).map fun p => first.gate (p,p.1,p.2+k)

theorem buildDiagonal_eq (k : Fin s) :
    (buildDiagonal u hs l b bs a k).value =
      (diagEdges bs (List.finRange s)
        (fun i => multiplier u (evalFactor u hs l b (a i))) k).map first.gate := by
  unfold buildDiagonal
  rw [Counted.bind_value,Counted.pure_value]
  have h := select (bs ×ˢ List.finRange s)
    (fun p => query u hs l b (a p.1) p.2 (p.2+k))
  simp only [query_value] at h
  unfold diagEdges
  rw [List.map_map,← h]
  rfl

def buildTop : Counted (List (List (CNOT (Wire B (Fin s))))) := do
  let layers ← Counted.scan (List.finRange s) (buildDiagonal u hs l b bs a)
  return layers ++ [((bs ×ˢ List.finRange s).map fun p => (p,p)).map second.gate]

theorem buildTop_eq :
    (buildTop u hs l b bs a).value = orderedLayers bs (List.finRange s)
      (fun i => multiplier u (evalFactor u hs l b (a i))) := by
  simp only [buildTop,Counted.bind_value,Counted.pure_value,Counted.scan_value,
    buildDiagonal_eq,orderedLayers]

theorem buildTop_work (hl : l.length ≤ s) :
    (buildTop u hs l b bs a).work ≤ s * (bs.length * s * matrixBudget s) := by
  rw [buildTop,Counted.bind_work,Counted.pure_work,Nat.add_zero]
  apply (Counted.scan_work_le _ _ (bs.length * s * matrixBudget s) ?_).trans_eq
    (by rw [List.length_finRange])
  intro k _
  rw [buildDiagonal,Counted.bind_work,Counted.pure_work,Nat.add_zero]
  apply (Counted.scan_work_le _ _ (matrixBudget s) ?_).trans_eq
    (by rw [List.length_product,List.length_finRange])
  intro p _
  simp only [query,Counted.bind_work,Counted.pure_work,Nat.add_zero]
  exact constants_work u hs l b _ hl

end QLDPCEncoding.AdditiveFFT.BinaryField
