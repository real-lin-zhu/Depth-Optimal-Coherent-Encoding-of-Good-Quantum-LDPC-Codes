import QLDPCEncoding.CoordinateDigits
import QLDPCEncoding.NestedEnumeration

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation OrderedTranslationTerms

def unpack (d : ℕ) (bs : List Bool) : Fin d → Fin 2 :=
  fun i => if bs[i.val]? = some true then 1 else 0

theorem unpack_digits (d : ℕ) (i : Fin (2^d)) :
    unpack d (digits d i.val) = finFunctionFinEquiv.symm i := by
  funext j
  rw [unpack,digit_at j.isLt]
  apply Fin.ext
  change (if some (decide (i.val / 2^j.val % 2 = 1)) = some true then
    (1 : Fin 2) else 0).val = i.val / 2^j.val % 2
  simp only [Option.some.injEq,decide_eq_true_eq]
  split
  · exact (show _ = 1 from ‹_›).symm
  · change 0 = _
    omega

/-- Charge a full word traversal for every indexed bit read. -/
def coefficientScan (d : ℕ) : Counted (List (Fin d → Fin 2)) := do
  let ws ← bitMasks d
  Counted.scan ws (fun bs => (⟨unpack d bs,d*(d+2)+1⟩ : Counted _))

theorem coefficientScan_spec (d : ℕ) :
    (coefficientScan d).value = enumerate (finFunctionFinEquiv (n := d) (m := 2)).symm ∧
    (coefficientScan d).work ≤ 2^d*(d+3)^2 := by
  obtain ⟨e,h⟩ := bitMasks_spec d
  rw [coefficientScan,Counted.bind_value,Counted.bind_work,Counted.scan_value,e]
  constructor
  · apply List.ext_getElem
    · simp [enumerate]
    intro i hi hi'
    have hn : i < 2^d := by simpa using hi
    simp only [enumerate,List.getElem_map,List.getElem_range,List.getElem_finRange]
    exact unpack_digits d ⟨i,hn⟩
  · refine (Nat.add_le_add h (Counted.scan_work_le _ _ (d*(d+2)+1)
      (fun _ _ => le_rfl))).trans ?_
    rw [List.length_map,List.length_range]
    have hp : 1 ≤ 2^d := Nat.one_le_two_pow
    nlinarith [Nat.mul_le_mul_left (2^d) (Nat.zero_le d)]

end QLDPCEncoding.BinaryAddress
