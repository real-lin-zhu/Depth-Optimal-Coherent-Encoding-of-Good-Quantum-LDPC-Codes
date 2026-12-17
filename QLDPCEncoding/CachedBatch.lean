import QLDPCEncoding.BatchMaterialization

namespace QLDPCEncoding.AdditiveFFT.Suffix
open RowMap TableProgram BinaryKernelElimination

variable {U R T : Type} [Fintype R] [Fintype T] [DecidableEq U] [DecidableEq R] [DecidableEq T]
    {d m n p : ℕ} (u : Fin d ≃ U) (r : ℕ) (i : Fin m ≃ R) (j : Fin n ≃ T)
    (a : R → U) (hp : n+m ≤ 2^p) (M : Matrix (Fin m) (Fin n) Bit)

/-- Table arithmetic plus the full rectangle of candidate links, including
the two p-bit addresses even for zero entries. The tag pass charges
embedding all gates, including the copy and parity layers. -/
def component (s : Active U r) :=
  let data := tables M (flags i a s.val)
  let out := childOrder i j a s.val
  let matrix := readMatrix i j a s.val data.value
  let A := numberedMap i out (show m ≤ 2^p by omega) (childOrder_bound i a s.val hp) matrix
  let k := n + (residualRows i a s.val).length
  (⟨stage A, data.work + (2*(k*m) + (k*m)*(p+p+4))⟩ : Counted _)

def componentBound (m n p : ℕ) :=
  m*solveBudget m n + m*(m*(5*n+3)) + (2*(2^p*m) + (2^p*m)*(p+p+4))

theorem component_work (s : Active U r) :
    (component r i j a hp M s).work ≤ componentBound m n p := by
  have h := childOrder_bound i a s.val hp
  unfold component componentBound
  dsimp only
  exact Nat.add_le_add (tables_work _ _) (by gcongr)

/-- Collect the masked programs once. Each mask is labelled by its
variable set, then the common table layout is applied to the merged list. -/
def cachedBatch :=
  let L := materialize (component r i j a hp M) (activeMasks u r) (12*p+12)
  let e := CleanAddition.tableLayout (X := fun _ : Active U r => R)
    (Y := fun s => Children (T := T) a s.val)
    (V := fun s => LocalWork R (Children (T := T) a s.val) p p)
  (⟨CNOT.embedLayers e.toEmbedding L.value,L.work + L.value.length + L.value.flatten.length⟩ :
    Counted _)

theorem cachedBatch_eq :
    (cachedBatch u r i j a hp M).value = (batch u r i j a hp M).layers := by
  unfold cachedBatch
  dsimp only
  rw [materialize_eq _ _ (activeMasks_spec u r).1]
  rfl

def mergeBound (m n p : ℕ) :=
  let h := 12*p+12
  let g := h*(2^p)^2
  componentBound m n p + 1 + h + g + h*(1 + (h+2) + g) + h + g

theorem cachedBatch_work [Fintype U] :
    (cachedBatch u r i j a hp M).work ≤ 2^d * mergeBound m n p := by
  let h := 12*p+12
  let g := h*(2^p)^2
  let f := component r i j a hp M
  let ks := activeMasks u r
  let L := materialize f ks h
  have hl : ks.length ≤ 2^d := (activeMasks_spec u r).2.2
  have he := cachedBatch_eq u r i j a hp M
  have hd : L.value.length = h := by
    have hc := (batchCost u r i j a hp M).1
    rw [TableProgram.depth,← he] at hc
    exact (CNOT.embedLayers_depth _ _).symm.trans hc
  have hg : L.value.flatten.length ≤ 2^d*g := by
    have hc := (batchCost u r i j a hp M).2
    rw [TableProgram.gates,← he] at hc
    exact (CNOT.embedLayers_gateCount _ _).symm.le.trans hc
  have hw := materialize_work f ks h (componentBound m n p) g
    (fun s _ => component_work r i j a hp M s)
    (fun s _ => (oneCost r i j a hp M s).1.le.trans (show 6*p+5 ≤ h by unfold h; omega))
    (fun s _ => (oneCost r i j a hp M s).2)
  change L.work + L.value.length + L.value.flatten.length ≤ _
  rw [hd]
  have ht : 1 ≤ (2:ℕ)^d := Nat.one_le_two_pow
  calc
    _ ≤ (2^d*(componentBound m n p+1+h+g) +
         h*(2^d+2^d*(h+2)+2^d*g)) + 2^d*h + 2^d*g := by
      refine Nat.add_le_add (Nat.add_le_add (hw.trans ?_) (Nat.le_mul_of_pos_left _ ht)) hg
      gcongr
    _ = _ := by unfold mergeBound; dsimp only [h,g]; ring

end QLDPCEncoding.AdditiveFFT.Suffix
