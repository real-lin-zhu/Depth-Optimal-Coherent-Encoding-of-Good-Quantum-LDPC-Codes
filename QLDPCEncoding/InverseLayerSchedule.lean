import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Layer order for inverse addition

Load once, alternate the physical bank names in the forward traversal, read
the active bank, and undo the traversal and load. The second pass omits
the load. This schedule applies to both matching layers and the local
descriptors from which their gates are emitted.
-/

namespace QLDPCEncoding.InverseLayerSchedule

variable {R V L : Type*}

def bankName : ℕ → Bool
  | 0 => false
  | t + 1 => !(bankName t)

def rounds (bank : Bool → R → L) (steps : List R) : ℕ → List L
  | 0 => []
  | t + 1 => rounds bank steps t ++ steps.map (bank (bankName t))

def pass (load : V → L) (bank : Bool → R → L) (read : Bool → L) (steps : List R)
    (loads : List V) (T : ℕ) : List L :=
  let initial := loads.map load
  let forward := rounds bank steps T
  initial ++ forward ++ [read (bankName T)] ++ forward.reverse ++ initial.reverse

def compile (load : V → L) (bank : Bool → R → L) (read : Bool → L) (steps : List R)
    (loads : List V) (T : ℕ) : List L :=
  pass load bank read steps loads T ++ pass load bank read steps [] T

theorem length_rounds (bank : Bool → R → L) (steps : List R) (T : ℕ) :
    (rounds bank steps T).length = T * steps.length := by
  induction T with
  | zero => simp [rounds]
  | succ t ih => simp [rounds, ih, Nat.succ_mul]

theorem length_compile (load : V → L) (bank : Bool → R → L) (read : Bool → L) (steps : List R)
    (loads : List V) (T : ℕ) :
    (compile load bank read steps loads T).length = 4 * T * steps.length + 2 * loads.length + 2 := by
  simp only [compile, pass, List.length_append, List.length_reverse, List.length_map, length_rounds,
    List.length_cons, List.length_nil, Nat.zero_add]
  ring

private theorem map_rounds {M : Type*} (f : L → M) (bank : Bool → R → L) (steps : List R) (T : ℕ) :
    (rounds bank steps T).map f = rounds (fun b v => f (bank b v)) steps T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [rounds, ih, List.map_map, Function.comp_def]

theorem map_compile {M : Type*} (f : L → M) (load : V → L) (bank : Bool → R → L) (read : Bool → L)
    (steps : List R) (loads : List V) (T : ℕ) :
    (compile load bank read steps loads T).map f =
      compile (f ∘ load) (fun b v => f (bank b v)) (f ∘ read) steps loads T := by
  simp only [compile, pass, List.map_append, List.map_reverse, List.map_cons, List.map_nil,
    List.map_map, map_rounds, Function.comp_apply]

private theorem rounds_map_input {S : Type*} (bank : Bool → R → L) (f : S → R)
    (steps : List S) (T : ℕ) :
    rounds bank (steps.map f) T = rounds (fun b s => bank b (f s)) steps T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [rounds, ih, List.map_map, Function.comp_def]

theorem compile_map_inputs {S W : Type*} (load : V → L) (bank : Bool → R → L) (read : Bool → L)
    (f : S → R) (g : W → V) (steps : List S) (loads : List W) (T : ℕ) :
    compile load bank read (steps.map f) (loads.map g) T =
      compile (load ∘ g) (fun b s => bank b (f s)) read steps loads T := by
  simp only [compile, pass, rounds_map_input, List.map_map, List.map_nil, List.reverse_nil]

end QLDPCEncoding.InverseLayerSchedule
