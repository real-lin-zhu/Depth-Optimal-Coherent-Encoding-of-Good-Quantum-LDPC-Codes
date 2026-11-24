import QLDPCEncoding.SparseLayers

/-!
# Four-register CNOT programs

The input, target and the two borrowed banks are distinct registers even
when their labels coincide. Each instruction lists a parallel matching.
-/

namespace QLDPCEncoding

variable {I J : Type*} [DecidableEq J]

abbrev WorkState (I J : Type*) := Bits I × Bits J × Bits J × Bits J

inductive Layer (I J : Type*) where
  | load (m : Matching I J)
  | bank (swapped : Bool) (m : Matching J J)
  | read (swapped : Bool)

variable [Fintype J]

namespace Layer

def gateCount : Layer I J → ℕ
  | .load m => m.edges.card
  | .bank _ m => m.edges.card
  | .read _ => Fintype.card J

def apply : Layer I J → WorkState I J → WorkState I J
  | .load m, (x, y, a, b) => (x, y, a + m.linear x, b)
  | .bank false m, (x, y, a, b) => (x, y, a + m.linear b, b)
  | .bank true m, (x, y, a, b) => (x, y, a, b + m.linear a)
  | .read false, (x, y, a, b) => (x, y + b, a, b)
  | .read true, (x, y, a, b) => (x, y + a, a, b)

@[simp] theorem apply_apply (l : Layer I J) (s : WorkState I J) :
    l.apply (l.apply s) = s := by
  rcases s with ⟨x, y, a, b⟩
  cases l with
  | load m => simp [apply, add_assoc, binary_add_self]
  | bank swapped m => cases swapped <;> simp [apply, add_assoc, binary_add_self]
  | read swapped => cases swapped <;> simp [apply, add_assoc, binary_add_self]

end Layer

abbrev CNOTProgram (I J : Type*) := List (Layer I J)

namespace CNOTProgram

def gateCount (p : CNOTProgram I J) : ℕ := (p.map Layer.gateCount).sum

@[simp] theorem gateCount_nil : gateCount ([] : CNOTProgram I J) = 0 := rfl

@[simp] theorem gateCount_cons (l : Layer I J) (p : CNOTProgram I J) :
    gateCount (l :: p) = l.gateCount + gateCount p := rfl

/-- The layers execute in list order. -/
def run (p : CNOTProgram I J) (s : WorkState I J) : WorkState I J :=
  p.foldl (fun w l => l.apply w) s

@[simp] theorem run_nil (s : WorkState I J) : run [] s = s := rfl

@[simp] theorem run_cons (l : Layer I J) (p : CNOTProgram I J) (s : WorkState I J) :
    run (l :: p) s = run p (l.apply s) := rfl

@[simp] theorem run_append (p q : CNOTProgram I J) (s : WorkState I J) :
    run (p ++ q) s = run q (run p s) := List.foldl_append

@[simp] theorem run_reverse_run (p : CNOTProgram I J) (s : WorkState I J) :
    run p.reverse (run p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons l p ih =>
    simp only [List.reverse_cons, run_append, run_cons, ih, run_nil, Layer.apply_apply]

@[simp] theorem gateCount_append (p q : CNOTProgram I J) :
    gateCount (p ++ q) = gateCount p + gateCount q := by
  simp [gateCount]

@[simp] theorem gateCount_reverse (p : CNOTProgram I J) :
    gateCount p.reverse = gateCount p := by
  simp [gateCount]

@[simp] theorem gateCount_map_load (ls : SparseLayers I J) :
    gateCount (ls.map Layer.load) = ls.gateCount := by
  simp [gateCount, SparseLayers.gateCount, Function.comp_def, Layer.gateCount]

@[simp] theorem gateCount_map_bank (ls : SparseLayers J J) (b : Bool) :
    gateCount (ls.map (Layer.bank (I := I) b)) = ls.gateCount := by
  simp [gateCount, SparseLayers.gateCount, Function.comp_def, Layer.gateCount]

@[simp] theorem run_loads (ls : SparseLayers I J) (x : Bits I) (y a b : Bits J) :
    run (ls.map Layer.load) (x, y, a, b) = (x, y, a + ls.linear x, b) := by
  induction ls generalizing a with
  | nil => simp [SparseLayers.linear]
  | cons m ls ih =>
    simp [SparseLayers.linear, Layer.apply, ih, add_assoc]

theorem run_banks (ls : SparseLayers J J) (swapped : Bool)
    (x : Bits I) (y a b : Bits J) :
    run (ls.map (Layer.bank swapped)) (x, y, a, b) =
      if swapped then (x, y, a, b + ls.linear a) else (x, y, a + ls.linear b, b) := by
  induction ls generalizing a b with
  | nil => cases swapped <;> simp [SparseLayers.linear]
  | cons m ls ih =>
    cases swapped <;> simp [SparseLayers.linear, Layer.apply, ih, add_assoc]

end CNOTProgram

end QLDPCEncoding
