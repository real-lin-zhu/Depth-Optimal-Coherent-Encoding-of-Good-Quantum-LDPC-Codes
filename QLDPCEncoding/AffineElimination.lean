import QLDPCEncoding.EliminationWork

namespace QLDPCEncoding.BinaryKernelElimination

variable {n m : ℕ}

/-- Homogenize by adjoining the right-hand side at position zero.
Any kernel column starting with 1 projects to a solution. -/
def augmented (M : Matrix (Fin m) (Fin n) Bit) (b : Bits (Fin m))
    (i : Fin m) : Word (n+1) :=
  Vector.ofFn (Fin.cons (b i) (M i))

def system (M : Matrix (Fin m) (Fin n) Bit) (b : Bits (Fin m)) :=
  (List.finRange m).map (augmented M b)

def tail (x : Bits (Fin (n+1))) : Bits (Fin n) := fun j => x j.succ

theorem check_augmented (M : Matrix (Fin m) (Fin n) Bit) (b : Bits (Fin m))
    (i : Fin m) (x : Bits (Fin (n+1))) :
    check (augmented M b i) x = b i*x 0 + M.mulVec (tail x) i := by
  change (∑ j, word (augmented M b i) j * x j) = _
  rw [Fin.sum_univ_succ]
  simp [word,augmented,Matrix.mulVec,dotProduct,tail]
  apply Finset.sum_congr rfl
  intro j _
  change (Fin.cons (b i) (M i) : Bits (Fin (n+1))) j.succ * _ = _
  rw [Fin.cons_succ]

def takeColumn (T : State (n+1)) : Bits (Fin (n+1)) :=
  match Fin.find? (fun j : Fin T.size => decide (word T.columns[j.val] 0 = 1)) with
  | some j => word T.columns[j.val]
  | none => 0

theorem takeColumn_spec (T : State (n+1))
    (h : ∃ c, combine T.columns c 0 = 1) :
    takeColumn T 0 = 1 ∧ takeColumn T ∈ LinearMap.range (combine T.columns) := by
  let p := fun j : Fin T.size => decide (word T.columns[j.val] 0 = 1)
  have hp : ∃ j, p j = true := by
    by_contra! he
    obtain ⟨c,hc⟩ := h
    have hz (j : Fin T.size) : word T.columns[j.val] 0 = 0 := by
      have hn : word T.columns[j.val] 0 ≠ 1 := fun h => he j (decide_eq_true h)
      exact (show ∀ x : Bit, x ≠ 1 → x = 0 by decide) _ hn
    rw [combine_apply] at hc
    simp [hz] at hc
  unfold takeColumn
  cases he : Fin.find? p with
  | none => rw [Fin.find?_eq_some_find_of_exists hp] at he; contradiction
  | some j =>
    have hm : j ∈ Fin.find? p := by simp [he]
    have hj : word T.columns[j.val] 0 = 1 := of_decide_eq_true (Fin.mem_find?_iff.mp hm).1
    exact ⟨hj,Pi.single j 1,combine_single _ _⟩

/-- The clock includes the augmented rows, kernel elimination, the
scan of at most n+1 leading bits, and writing n output bits. -/
def solve (M : Matrix (Fin m) (Fin n) Bit) (b : Bits (Fin m)) : Counted (Word n) :=
  let a := kernelScan (system M b)
  ⟨Vector.ofFn (tail (takeColumn a.value)), m*(n+1)+a.work+a.value.size+n⟩

def solveBudget (m n : ℕ) :=
  m*(n+1)+((n+1)*(n+1)+(n+1)+m*rowBudget (n+1))+(n+1)+n

theorem solve_work (M : Matrix (Fin m) (Fin n) Bit) (b : Bits (Fin m)) :
    (solve M b).work ≤ solveBudget m n := by
  obtain ⟨he,hw⟩ := kernelScan_spec (system M b)
  rw [show (system M b).length = m by simp [system]] at hw
  dsimp only [solve,solveBudget]
  rw [he]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hw _)
    (kernelColumns_size_le _)) _

theorem solve_value (M : Matrix (Fin m) (Fin n) Bit) (b : Bits (Fin m))
    (h : ∃ x, M.mulVec x = b) :
    M.mulVec (word (solve M b).value) = b := by
  let rows := system M b
  let T := kernelColumns rows
  have hr := (kernelColumns_spec rows).2
  obtain ⟨x,hx⟩ := h
  let y : Bits (Fin (n+1)) := Fin.cons 1 x
  have htail : tail y = x := by funext i; simp [tail,y]
  have hy : y ∈ LinearMap.range (combine T.columns) := by
    apply (hr _).mpr
    intro row hrow
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrow
    rw [check_augmented,htail,hx,show y 0 = 1 by simp [y],mul_one,binary_add_self]
  obtain ⟨c,hc⟩ := hy
  obtain ⟨hz,ht⟩ := takeColumn_spec T ⟨c,by rw [hc]; simp [y]⟩
  have hout : word (solve M b).value = tail (takeColumn T) := by
    funext i
    simp [word,solve,(kernelScan_spec _).1,T,rows]
  rw [hout]
  funext i
  have hh := (hr _).mp ht (augmented M b i) (List.mem_map_of_mem (List.mem_finRange i))
  rw [check_augmented,hz,mul_one] at hh
  exact (show ∀ a b : Bit, a+b = 0 → b = a by decide) _ _ hh

end QLDPCEncoding.BinaryKernelElimination
