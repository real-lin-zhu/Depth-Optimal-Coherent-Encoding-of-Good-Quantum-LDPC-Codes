import QLDPCEncoding.Algebra
import QEC.Coding.Core.Definitions

/-!
# Finite sequential mismatch descent

The finite list contains the allowed local patches. A fixed list order
makes the choice deterministic. The certificate bounds the number of
successful moves and establishes the stopping condition.
-/

namespace QLDPCEncoding

open QEC.Coding

namespace LocalDescent

variable {F Move : Type*} [Fintype F]

def run (patch : Move → Bits F) (moves : List Move) (z : Bits F) : Bits F :=
  moves.foldl (fun word move => word + patch move) z

def descend (patch : Move → Bits F) (allowed : List Move) (z : Bits F) : List Move :=
  match h : allowed.find? (fun m => decide (HammingWeight (z + patch m) < HammingWeight z)) with
  | none => []
  | some m => m :: descend patch allowed (z + patch m)
termination_by HammingWeight z
decreasing_by
  have hm : decide (HammingWeight (z + patch m) < HammingWeight z) = true :=
    List.find?_some (p := fun x : Move =>
      decide (HammingWeight (z + patch x) < HammingWeight z)) h
  exact of_decide_eq_true hm

theorem descend_spec (patch : Move → Bits F) (allowed : List Move) (z : Bits F) :
    let moves := descend patch allowed z
    let result := run patch moves z
    (∀ m ∈ moves, m ∈ allowed) ∧
      moves.length + HammingWeight result ≤ HammingWeight z ∧
      ∀ m ∈ allowed, HammingWeight result ≤ HammingWeight (result + patch m) := by
  dsimp only
  rw [descend]
  split
  · rename_i hn
    refine ⟨by simp, by simp [run], ?_⟩
    intro m hm
    have h := List.find?_eq_none.mp hn m hm
    exact le_of_not_gt (fun hc => h (decide_eq_true hc))
  · rename_i m hsome
    have hm : decide (HammingWeight (z + patch m) < HammingWeight z) = true :=
      List.find?_some (p := fun x : Move =>
        decide (HammingWeight (z + patch x) < HammingWeight z)) hsome
    have hdrop := of_decide_eq_true hm
    obtain ⟨hallowed, hweight, hstop⟩ := descend_spec patch allowed (z + patch m)
    refine ⟨?_, ?_, hstop⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | h
      · exact List.mem_of_find?_eq_some hsome
      · exact hallowed n h
    · simp only [run, List.foldl_cons, List.length_cons] at hweight ⊢
      omega
termination_by HammingWeight z
decreasing_by exact hdrop

end LocalDescent

end QLDPCEncoding
