import QLDPCEncoding.IndexedLookup
import QLDPCEncoding.EmbeddedLayers

namespace QLDPCEncoding.BitListing
variable {n m : ℕ} {W : Type}

def wiring (order : Fin n ≃ W) (e : W ↪ Fin m) :=
  (List.finRange n).map fun i => (e (order i),i.val)

def pairs (g : CNOT (Fin m)) := (g.control,g.target)

def addressGates (w : ℕ) (order : Fin n ≃ W) (sources : List (Fin m × ℕ))
    (L : List (List (CNOT W))) : Counted (Option (List (Fin m × Fin m))) := do
  let cs ← fetch w (L.flatten.map fun g => (order.symm g.control).val) sources
  let ts ← fetch w (L.flatten.map fun g => (order.symm g.target).val) sources
  (⟨Option.map₂ List.zip cs ts,L.flatten.length*(6*w+6)⟩ : Counted _)

theorem fetch_wires (hm : 0 < m) (w : ℕ) (order : Fin n ≃ W) (e : W ↪ Fin m)
    (sources : List (Fin m × ℕ)) (hs : sources.Perm (wiring order e))
    {α : Type} (xs : List α) (name : α → W) :
    let z := fetch w (xs.map fun g => (order.symm (name g)).val) sources
    z.value = some (xs.map fun g => e (name g)) ∧
      z.work ≤ fetchBudget w (xs.length+n) := by
  let f := fun k => if h : k < n then e (order ⟨k,h⟩) else (⟨0,hm⟩ : Fin m)
  have he (i : Fin n) : f i.val = e (order i) := by simp [f,i.isLt]
  have hlen : sources.length = n := hs.length_eq.trans (by simp [wiring])
  obtain ⟨a,b⟩ := fetch_spec w f (xs.map fun g => (order.symm (name g)).val) sources (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (hs.mem_iff.mp hy)
    exact (he i).symm) (by
    intro k hk
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hk
    exact hs.mem_iff.mpr (List.mem_map.mpr
      ⟨order.symm (name g),List.mem_finRange _,Prod.ext (he _).symm rfl⟩))
  rw [List.length_map,hlen] at b
  refine ⟨a.trans ?_,b⟩
  simp [List.map_map,Function.comp_def,he]

theorem addressGates_spec (hm : 0 < m) (w : ℕ) (order : Fin n ≃ W) (e : W ↪ Fin m)
    (sources : List (Fin m × ℕ)) (hs : sources.Perm (wiring order e))
    (L : List (List (CNOT W))) :
    let z := addressGates w order sources L
    z.value = some ((CNOT.embedLayers e L).flatten.map pairs) ∧
    z.work ≤ 2*fetchBudget w (L.flatten.length+n) + L.flatten.length*(6*w+6) := by
  obtain ⟨hc,bc⟩ := fetch_wires hm w order e sources hs L.flatten CNOT.control
  obtain ⟨ht,bt⟩ := fetch_wires hm w order e sources hs L.flatten CNOT.target
  simp only [addressGates,Counted.bind_value,Counted.bind_work,hc,ht]
  constructor
  · rw [CNOT.flatten_embedLayers,List.map_map]
    generalize L.flatten = gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change some ((e g.control,e g.target) :: _) = some ((e g.control,e g.target) :: _)
      exact congrArg (Option.map (List.cons (e g.control,e g.target))) ih
  · rw [two_mul,Nat.add_assoc]
    exact Nat.add_le_add bc (Nat.add_le_add_right bt _)

end QLDPCEncoding.BitListing
