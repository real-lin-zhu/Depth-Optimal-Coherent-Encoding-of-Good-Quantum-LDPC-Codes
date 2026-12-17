import QLDPCEncoding.BankLookup

namespace QLDPCEncoding.AdditiveFFT
open BitListing PrefixAllocation

variable {K I J M : Type} {b : ℕ} (banks : K → Bank) (key : K ↪ ℕ)
  (e : I ⊕ J ↪ M) (num : M → Fin b)

def listBankGates (w : ℕ) (ks : List K)
    (ls : List (List (CNOT (AdditionWires I J (Scratch banks))))) :
    Counted (Option (List (ℕ × ℕ))) := do
  let rows := ls.map (List.map (ends (port banks e num)))
  let rs ← translatePorts banks key w ks rows
  match rs with
  | none => return none
  | some gates =>
    batchGates w (fun i => (banks i).order.items.length) key ks b gates.flatten

theorem listBankGates_spec (w : ℕ) (ks : List K) (ha : ∀ i, i ∈ ks)
    (ls : List (List (CNOT (AdditionWires I J (Scratch banks))))) :
    let z := listBankGates banks key e num w ks ls
    let sizes := fun i => Fintype.card (banks i).index.carrier
    let dst := batchGates w sizes key ks b
      (ls.flatten.map (ends (name key sizes (fun i => (banks i).address) e num)))
    z.value = dst.value ∧
      z.work ≤ resolveBudget w ls.flatten.length ls.length
        (total sizes ks + ls.flatten.length + ls.flatten.length) + dst.work := by
  let rows := ls.map (List.map (ends (port banks e num)))
  obtain ⟨h,hc⟩ := translatePorts_spec banks key w ks ha rows
  let sizes := fun i => Fintype.card (banks i).index.carrier
  let f := fun p : Port banks × Port banks => (portName banks key p.1,portName banks key p.2)
  have hr : (rows.map (List.map f)).flatten =
      ls.flatten.map (ends (name key sizes (fun i => (banks i).address) e num)) := by
    rw [← List.map_flatten]
    unfold rows
    rw [← List.map_flatten,List.map_map]
    congr 1
    funext g
    exact Prod.ext (port_name banks key e num g.control) (port_name banks key e num g.target)
  have hs : (fun i => (banks i).order.items.length) = sizes :=
    funext fun i => (banks i).order.length
  have hl : rows.flatten.length = ls.flatten.length := by
    unfold rows
    rw [← List.map_flatten,List.length_map]
  have hd : rows.length = ls.length := List.length_map _
  rw [hl,hd,hs] at hc
  unfold listBankGates
  simp only [Counted.bind_value,Counted.bind_work]
  rw [h]
  change (batchGates w _ key ks b (rows.map (List.map f)).flatten).value = _ ∧
    (translatePorts banks key w ks rows).work +
      (batchGates w _ key ks b (rows.map (List.map f)).flatten).work ≤ _
  rw [hr,hs]
  exact ⟨rfl,Nat.add_le_add_right hc _⟩

end QLDPCEncoding.AdditiveFFT
