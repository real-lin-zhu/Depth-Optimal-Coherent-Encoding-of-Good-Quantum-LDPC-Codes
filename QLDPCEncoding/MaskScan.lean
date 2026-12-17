import QLDPCEncoding.MaskCounter
import QLDPCEncoding.CachedBatch

namespace QLDPCEncoding.AdditiveFFT.Suffix
open TailEvaluation TableProgram

variable {U : Type} {d : ℕ} (u : Fin d ≃ U) (r : ℕ)

/-- A bit lookup from the head visits at most d cells. Reserve another
d steps for the cardinality scan and d for mapping the retained set
through the supplied order. The comparison is on a local counter. -/
def maskFromBits (d : ℕ) (bs : List Bool) : Counted (Finset (Fin d)) :=
  ⟨asMask d bs,d*(d+1)+2*d+2⟩

def scanActive : Counted (List (Active U r)) := do
  let bits ← bitMasks d
  let sets ← Counted.scan bits (maskFromBits d)
  let small := sets.filterMap fun (s : Finset (Fin d)) => if h : s.card ≤ r then some (⟨s,h⟩ : Active (Fin d) r) else none
  pure (small.map (translate u r))

theorem scanActive_eq : (scanActive u r).value = activeMasks u r := by
  simp only [scanActive,Counted.bind_value,Counted.pure_value,Counted.scan_value,
    maskFromBits,bitMasks_eq,activeMasks,selectMasks]

theorem scanActive_work :
    (scanActive u r).work ≤ 1 + 2^d*(d*(d+1)+4*d+5) := by
  have h := (bitMasks_spec d).2
  have ht := Counted.scan_work_le (bitMasks d).value (maskFromBits d)
    (d*(d+1)+2*d+2) (fun _ _ => le_rfl)
  rw [show (bitMasks d).value.length = 2^d by rw [(bitMasks_spec d).1]; simp] at ht
  simp only [scanActive,Counted.bind_work,Counted.pure_work,Nat.add_zero]
  exact (Nat.add_le_add h ht).trans_eq (by ring)

variable {R T : Type} [Fintype R] [Fintype T] [DecidableEq U] [DecidableEq R] [DecidableEq T]
    {m n p : ℕ} (i : Fin m ≃ R) (j : Fin n ≃ T)
    (a : R → U) (hp : n+m ≤ 2^p) (M : Matrix (Fin m) (Fin n) Bit)

def scanBatch := do
  let ks ← scanActive u r
  let L := materialize (component r i j a hp M) ks (12*p+12)
  let e := CleanAddition.tableLayout (X := fun _ : Active U r => R)
    (Y := fun s => Children (T := T) a s.val)
    (V := fun s => RowMap.LocalWork R (Children (T := T) a s.val) p p)
  (⟨CNOT.embedLayers e.toEmbedding L.value,L.work + L.value.length + L.value.flatten.length⟩ :
    Counted _)

theorem scanBatch_eq :
    (scanBatch u r i j a hp M).value = (batch u r i j a hp M).layers := by
  simp only [scanBatch,Counted.bind_value,scanActive_eq]
  exact cachedBatch_eq u r i j a hp M

theorem scanBatch_work [Fintype U] :
    (scanBatch u r i j a hp M).work ≤
      1 + 2^d*(d*(d+1)+4*d+5+mergeBound m n p) := by
  simp only [scanBatch,Counted.bind_work,scanActive_eq]
  exact (Nat.add_le_add (scanActive_work u r) (cachedBatch_work u r i j a hp M)).trans_eq
    (by ring)

end QLDPCEncoding.AdditiveFFT.Suffix
