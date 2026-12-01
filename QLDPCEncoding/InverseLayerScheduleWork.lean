import QLDPCEncoding.InverseLayerSchedule
import QLDPCEncoding.OrdinalTableWork

/-!
# Work of building the inverse layer descriptors

Enumerate the rounds with a packed binary cursor and build their descriptors
in reverse order. Assemble the two passes from the same forward and reverse
descriptor lists.
-/

namespace QLDPCEncoding.InverseLayerSchedule

open BinaryWordWork (ordinalReadWork)

variable {R V L : Type*}

private def pushRound (bank : Bool → R → L) (steps : List R)
    (state : Counted (List L × Bool)) (_ : Unit) : Counted (List L × Bool) :=
  let next := (steps.map (bank state.value.2)).reverseAux state.value.1
  ⟨(next, !state.value.2), state.work + (8 * steps.length + 6)⟩

private def roundCursor (T : ℕ) : Counted (List Unit) :=
  Counted.listOfFnWithWork (fun _ : Fin T => pure ())

private theorem roundCursor_value (T : ℕ) : (roundCursor T).value = List.replicate T () := by
  simp only [roundCursor, Counted.listOfFnWithWork_value, Counted.pure_value, List.ofFn_const]

private theorem roundCursor_work_le (T : ℕ) : (roundCursor T).work ≤ (T + 1) * ordinalReadWork 0 T := by
  simpa only [roundCursor, Nat.zero_add] using
    (Counted.listOfFnWithWork_work_le_read (fun _ : Fin T => (pure () : Counted Unit)) 0
      (fun _ => Nat.le_refl _))

private theorem replicate_fold (bank : Bool → R → L) (steps : List R) (T : ℕ) :
    (List.replicate T ()).foldl (pushRound bank steps) ⟨([], false), 1⟩ =
      ⟨((rounds bank steps T).reverse, bankName T), 1 + T * (8 * steps.length + 6)⟩ := by
  induction T with
  | zero => simp only [List.replicate_zero, List.foldl_nil, rounds, List.reverse_nil, bankName,
      Nat.zero_mul, Nat.add_zero]
  | succ T ih =>
    rw [List.replicate_add, List.foldl_append, ih]
    simp only [List.replicate_succ, List.replicate_zero, List.foldl_cons, List.foldl_nil,
      pushRound, rounds, bankName, List.reverse_append, List.reverseAux_eq, Nat.succ_mul, Nat.add_assoc]

private def reverseRoundsWithWork (bank : Bool → R → L) (steps : List R) (T : ℕ) :
    Counted (List L × Bool) :=
  let cursor := roundCursor T
  let out := cursor.value.foldl (pushRound bank steps) ⟨([], false), 1⟩
  ⟨out.value, cursor.work + out.work⟩

private theorem reverseRoundsWithWork_value (bank : Bool → R → L) (steps : List R) (T : ℕ) :
    (reverseRoundsWithWork bank steps T).value = ((rounds bank steps T).reverse, bankName T) := by
  simp only [reverseRoundsWithWork, roundCursor_value, replicate_fold]

private theorem reverseRoundsWithWork_work (bank : Bool → R → L) (steps : List R) (T : ℕ) :
    (reverseRoundsWithWork bank steps T).work = (roundCursor T).work + 1 + T * (8 * steps.length + 6) := by
  simp only [reverseRoundsWithWork, roundCursor_value, replicate_fold, Nat.add_assoc]

/-- Build the original instruction order and count both cursor and list work. -/
def compileWithWork (load : V → L) (bank : Bool → R → L) (read : Bool → L)
    (steps : List R) (loads : List V) (T : ℕ) : Counted (List L) :=
  let backward := reverseRoundsWithWork bank steps T
  let forward := backward.value.1.reverse
  let initial := loads.map load
  let readLayer := read backward.value.2
  let first := initial ++ forward ++ [readLayer] ++ backward.value.1 ++ initial.reverse
  let second := forward ++ [readLayer] ++ backward.value.1
  ⟨first ++ second, backward.work + 24 * (loads.length + backward.value.1.length + 1)⟩

theorem compileWithWork_value (load : V → L) (bank : Bool → R → L) (read : Bool → L)
    (steps : List R) (loads : List V) (T : ℕ) :
    (compileWithWork load bank read steps loads T).value = compile load bank read steps loads T := by
  simp only [compileWithWork, reverseRoundsWithWork_value, List.reverse_reverse, compile, pass,
    List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]

theorem compileWithWork_work_le (load : V → L) (bank : Bool → R → L) (read : Bool → L)
    (steps : List R) (loads : List V) (T : ℕ) :
    (compileWithWork load bank read steps loads T).work ≤
      40 * (T + 1) * (steps.length + loads.length + 1) + (T + 1) * ordinalReadWork 0 T := by
  let cap := 40 * (steps.length + loads.length + 1)
  let cursor := (roundCursor T).work
  have hList : T * (32 * steps.length + 6) + (24 * loads.length + 25) ≤
      40 * (T + 1) * (steps.length + loads.length + 1) := calc
    _ ≤ T * cap + cap := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by dsimp only [cap]; omega)) (by dsimp only [cap]; omega)
    _ = _ := by dsimp only [cap]; ring
  calc
    _ = T * (32 * steps.length + 6) + (24 * loads.length + 25) + cursor := by
      simp only [compileWithWork, reverseRoundsWithWork_work, reverseRoundsWithWork_value,
        List.length_reverse, length_rounds, cursor]
      ring
    _ ≤ _ := Nat.add_le_add hList (roundCursor_work_le T)

end QLDPCEncoding.InverseLayerSchedule
