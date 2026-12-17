import QLDPCEncoding.VariableSkip

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation

def variableWork (m : ℕ) := 1 + m*(2*m+3) + m*(44*m+4)

def variablePair (w : ℕ) (p i : List Bool) : Counted (List Bool × List Bool) := do
  let y ← skipVariable w false p i
  let z ← skipVariable w true p y
  pure (y,z)

/-- Generate a table of parent and child positions in child order. -/
def residualVariables (w n : ℕ) (excluded : List Bool) : Counted (List (List Bool × List Bool)) := do
  let is ← enumerateBits n (digits w 0)
  Counted.scan is (variablePair w excluded)

variable {P : Type} [DecidableEq P] {n m : ℕ}

theorem residualVariables_spec (hm : n+1 ≤ m)
    (e : Fin (n+1) ≃ P) (x : P) :
    let z := residualVariables m n (digits m (e.symm x).val)
    z.value = (List.finRange n).map (fun i =>
      (digits m (e.symm (withoutIndex e x i).val).val,digits m i.val)) ∧
    z.work ≤ variableWork m := by
  have hpow := hm.trans (Nat.lt_two_pow_self (n := m)).le
  obtain ⟨he,hb⟩ := enumerateBits_spec m n 0
  have hr : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hr,List.map_map] at he
  simp only [Function.comp_def,zero_add] at he
  have pair (i : Fin n) :
      let z := variablePair m (digits m (e.symm x).val) (digits m i.val)
      z.value = (digits m (e.symm (withoutIndex e x i).val).val,digits m i.val) ∧
        z.work ≤ 44*m+4 := by
    obtain ⟨ha,hc,hd⟩ := skipVariable_spec m hpow (e.symm x) i
    have hs : e.symm (withoutIndex e x i).val = (e.symm x).succAbove i := e.symm_apply_apply _
    simp only [variablePair,Counted.bind_value,Counted.bind_work,Counted.pure_work,
      Counted.pure_value,add_zero,ha,hc,hs]
    exact ⟨trivial,hd⟩
  simp only [residualVariables,Counted.bind_work,Counted.bind_value,he,Counted.scan_value,
    List.map_map,Function.comp_def]
  constructor
  · exact List.map_congr_left fun i _ => (pair i).1
  · apply Nat.add_le_add (hb.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by omega : n ≤ m)) _))
    apply le_trans (Counted.scan_work_le _ _ (44*m+4) ?_)
    · rw [List.length_map,List.length_finRange]
      exact Nat.mul_le_mul_right _ (by omega)
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact (pair j).2

theorem variableWork_le (hm : 4 ≤ m) : variableWork m ≤ m^6 := by
  have h := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hm 4)
  rw [← pow_add] at h
  apply le_trans _ h
  unfold variableWork
  nlinarith

end QLDPCEncoding.AdditiveFFT
