import QLDPCEncoding.BankGates
import QLDPCEncoding.MaskCounter

namespace QLDPCEncoding.AdditiveFFT
open PrefixAllocation TailEvaluation

variable {X : Type} {K I J M : Type} {b : ℕ}

def portStream (f : X → Counted (List Bool)) : List X → Counted (List (List Bool))
  | [] => ⟨[],0⟩
  | x::xs =>
    let a := f x
    let z := portStream f xs
    ⟨a.value::z.value,a.work+z.work⟩

theorem portStream_spec {f : X → Counted (List Bool)} {g : X → ℕ} {w c : ℕ}
    (h : ∀ x, (f x).value = digits w (g x) ∧ (f x).work ≤ c) (xs : List X) :
    (portStream f xs).value = (xs.map g).map (digits w) ∧
    (portStream f xs).work ≤ xs.length*c := by
  induction xs with
  | nil => simp [portStream]
  | cons i is ih =>
    simp only [portStream,List.map_cons,List.length_cons,(h i).1,ih.1,Nat.succ_mul]
    exact ⟨trivial,by have := (h i).2; omega⟩

variable (banks : K → Bank) (key : K ↪ ℕ) (e : I ⊕ J ↪ M) (num : M → Fin b)

def portRequests (ks : List K) (ls : List (List (CNOT (AdditionWires I J (Scratch banks))))) :=
  let slots := ks.flatMap fun i => (banks i).order.items.map fun x =>
    (Sum.inr (Sum.inr (Sigma.mk i x)) : AdditionWires I J (Scratch banks))
  slots ++ ls.flatten.map CNOT.control ++ ls.flatten.map CNOT.target

theorem portRequests_length (ks : List K)
    (ls : List (List (CNOT (AdditionWires I J (Scratch banks))))) :
    (portRequests banks ks ls).length =
      total (fun i => (banks i).order.items.length) ks + 2*ls.flatten.length := by
  simp only [portRequests,List.length_append,List.length_flatMap,List.length_map,
    List.map_map,Function.comp_def,total]
  omega

theorem portRequests_keys (ks : List K)
    (ls : List (List (CNOT (AdditionWires I J (Scratch banks))))) :
    let rows := ls.map (List.map (ends (port banks e num)))
    (portRequests banks ks ls).map (portKey banks key ∘ port banks e num) =
      (ks.flatMap (bankRows banks key)).map Prod.snd ++
      rows.flatten.map (fun x => portKey banks key x.1) ++
      rows.flatten.map (fun x => portKey banks key x.2) := by
  have hr : ks.flatMap (bankRows banks key) = ks.flatMap (fun i =>
      (banks i).order.items.map fun x =>
        (portName banks key (.inr ⟨i,x⟩),portKey banks key (.inr ⟨i,x⟩))) := by
    rw [show bankRows banks key = _ from funext (bankRows_eq banks key)]
  dsimp only
  rw [hr]
  simp only [portRequests,List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
    ← List.map_flatten,ends]
  rfl

end QLDPCEncoding.AdditiveFFT
