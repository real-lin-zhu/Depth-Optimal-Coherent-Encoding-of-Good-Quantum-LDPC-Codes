import QLDPCEncoding.NodeSchedule
import QLDPCEncoding.Counted

namespace QLDPCEncoding.AdditiveFFT

/-- Evaluate the binomial coefficient by exact divisions along a
diagonal, visiting at most p+1 entries. -/
def chooseEntry : ℕ → ℕ → Counted ℕ
  | _,0 => ⟨1,1⟩
  | 0,_+1 => ⟨0,1⟩
  | p+1,i+1 =>
    let x := chooseEntry p i
    ⟨(p+1)*x.value/(i+1),x.work+5⟩

theorem chooseEntry_spec (p i : ℕ) :
    (chooseEntry p i).value = p.choose i ∧ (chooseEntry p i).work ≤ 1+5*p := by
  induction p generalizing i with
  | zero => cases i <;> simp [chooseEntry]
  | succ p ih =>
    cases i with
    | zero => simp [chooseEntry]
    | succ i =>
      obtain ⟨he,hw⟩ := ih i
      rw [chooseEntry]
      constructor
      · dsimp only
        rw [he,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
      · dsimp only
        omega

def degreeCodes (m u k i v : ℕ) : List TaskCode :=
  List.replicate (extraRows m u v (k-i)) ⟨u,k-i,false⟩ ++
  List.replicate v ⟨if v < m^3 then u else u-1,k-i,decide (v < m^3)⟩

theorem nodeRows (m L d k : ℕ) :
    nodeSchedule m L d k =
      (List.finRange (min (10*L) k+1)).flatMap fun i =>
        degreeCodes m (d-10*L) k i.val ((10*L).choose i.val) := by
  rw [nodeSchedule,nodeKeys,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [List.map_map,List.map_append,Function.comp_def,nodeCode,laneCode,
    List.map_const',List.length_finRange,degreeCodes]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_map,List.getElem_replicate]

/-- Count integer operations for computing each degree size and
enumerating the two lists of child tasks. -/
def nodeProgram (m L d k : ℕ) : Counted (List TaskCode) := do
  let is := List.finRange (min (10*L) k+1)
  let vs ← Counted.scan is (fun i => chooseEntry (10*L) i.val)
  let rows := (is.zip vs).flatMap fun p => degreeCodes m (d-10*L) k p.1.val p.2
  (⟨rows,1+is.length*32+rows.length*6⟩ : Counted _)

def nodeBase (L : ℕ) := 1+(10*L+1)*(33+5*(10*L))

theorem nodeProgram_spec (m L d k : ℕ) :
    (nodeProgram m L d k).value = nodeSchedule m L d k ∧
    (nodeProgram m L d k).work ≤ nodeBase L+(nodeSchedule m L d k).length*6 := by
  let is := List.finRange (min (10*L) k+1)
  let f := fun i : Fin (min (10*L) k+1) => chooseEntry (10*L) i.val
  have he : (is.zip (Counted.scan is f).value).flatMap
      (fun p => degreeCodes m (d-10*L) k p.1.val p.2) = nodeSchedule m L d k := by
    rw [nodeRows,Counted.scan_value]
    change _ = is.flatMap _
    generalize is = js
    induction js with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.flatMap_cons,ih]
      rw [show (f x).value = _ from (chooseEntry_spec _ _).1]
  have b := Counted.scan_work_le is f (1+5*(10*L)) (fun i _ => (chooseEntry_spec _ _).2)
  simp only [nodeProgram,Counted.bind_value,Counted.bind_work]
  refine ⟨he,?_⟩
  apply (Nat.add_le_add_right b _).trans
  dsimp only [is,f] at he
  rw [he]
  simp only [is,List.length_finRange,nodeBase]
  nlinarith [Nat.mul_le_mul_right (33+5*(10*L)) (Nat.min_le_left (10*L) k)]

end QLDPCEncoding.AdditiveFFT
