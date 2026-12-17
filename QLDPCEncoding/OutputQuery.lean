import QLDPCEncoding.BoundaryOffsets
import QLDPCEncoding.RankProgram
import QLDPCEncoding.ForestSpace

namespace QLDPCEncoding.AdditiveFFT
open EvalTree VisitIndex TailEvaluation BinaryAddress
variable {K : Type} [Fintype K] [DecidableEq K] (t : K → Task) (o : VisitOrder K)
    {m w n : ℕ} {u : VisitIndex o}

/-- The mask bits select variables in the task's variable order.
Keep the low m+1 bits of the parent ordinal to address its output offset. -/
def outputQuery (m : ℕ) (ts : List BitStore) (parent : RankProgram) (mask : List Bool) :=
  let r := parent.run
  let z := prefixQuery ts (r.value.take (m+1)) mask
  (⟨z.value,r.work+2*(m+1)+z.work⟩ : Counted (List Bool))

def outputTables (m : ℕ) :=
  storeColumns (m+1) (m+1) (outputOffsets t o (m+1)).value

theorem outputQuery_spec (a : Reader u n w) (hw : m+1 ≤ w)
    (hv : volume t ≤ 2^m) (x : FamilyOut t) :
    let mask := digits (m+1) ((VisitIndex.masks (t x.1).order).rank x.2)
    let z := outputQuery m (outputTables t o m).value (a.path x.1) mask
    z.value = digits (m+1) (outputNumber t o u x).val ∧
    z.work ≤ n*queryRate w + 2*(m+1) + queryRate (m+1) := by
  rcases x with ⟨i,y⟩
  have ho : o.items.length ≤ 2^(m+1) := by
    rw [visitLength]
    exact ((rootsBound t).trans hv).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨he,hc,_⟩ := prefixQuery_spec (p := fun i => (t i).outputs.order.toVisitOrder)
    u (fun i => VisitIndex.masks (t i).order) (m+1) (by omega) ho i y
  obtain ⟨hr,hb⟩ := a.spec i
  dsimp only [outputQuery,outputTables,outputOffsets]
  rw [hr,takeDigits hw]
  exact ⟨he,(Nat.add_le_add (Nat.add_le_add_right hb _) hc.le)⟩

theorem outputTables_le (hm : 4 ≤ m) (hv : volume t ≤ 2^m) :
    (outputTables t o m).work ≤ 2^m*m^5 := by
  have ho : o.items.length ≤ 2^m := by rw [visitLength]; exact (rootsBound t).trans hv
  have hl : (outputOffsets t o (m+1)).value.length = o.items.length := by
    rw [(outputOffsets_spec t o hv).1,List.length_map]
    exact directory_length _ _ _
  rw [outputTables,storeColumns_work,hl]
  have ha : 1 ≤ 2^m := Nat.one_le_two_pow
  calc
    _ ≤ 2^m+(2*m)*(2^m*(4*(2*m)+7)+3*2^m) := by gcongr <;> omega
    _ = 2^m*(1+16*m^2+20*m) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      have h := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hm 3)
      rw [← pow_add,show 3+2 = 5 from rfl] at h
      nlinarith

end QLDPCEncoding.AdditiveFFT
