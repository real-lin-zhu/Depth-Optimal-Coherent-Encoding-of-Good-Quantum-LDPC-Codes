import QLDPCEncoding.RowRange
import QLDPCEncoding.RecordPrice

namespace QLDPCEncoding.FastLine.NumericRows

def shiftWork (w n : ℕ) (a : Shift) (ls : Lines) :=
  (writePairs (w+1) (a.run (w+1) n) ls).work

theorem shiftWork_le {w n : ℕ} (a : Shift) (ls : Lines)
    (hn : 2*n ≤ 2^w) (h : InRange (2^w) ls) :
    shiftWork w n a ls ≤ cells ls * recordPrice w := by
  have hw : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hf : Realizes (w+1) (32*(w+1+1)) (a.apply n) (a.run (w+1) n) :=
    fun i hi => a.run_spec _ n i (hn.trans_lt hw) hi
  apply (hf.rows ls (h.mono hw.le)).2.trans
  rw [cells,add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (recordPrice_pos w))
    (Nat.mul_le_mul_left _ (by unfold recordPrice; ring_nf; omega))

def plusWork (w n : ℕ) (x y : NumericRows) :=
  shiftWork w n (.sumRight x.span) y.layers

def composeWork (w n : ℕ) (x y : NumericRows) :=
  2*shiftWork w n (.down n) x.layers + shiftWork w n (.up n x.span) y.layers

def dyadicWork (w n k : ℕ) (x : NumericRows) :=
  2^k*shiftWork w n (.exchange n) x.layers +
    shiftWork w n (.inside n) (cycles n k x)

variable {w n : ℕ} {x y : NumericRows}

theorem plusWork_le (hy : WellFormed n y) (h : extent n (plus n x y) ≤ 2^w) :
    plusWork w n x y ≤ (emit (plus n x y)).work * recordPrice w := by
  have he := (plus_extent n x y).2.trans h
  apply (shiftWork_le _ _ ((Nat.le_add_right _ _).trans he) (InRange.mono hy he)).trans
  apply Nat.mul_le_mul_right
  simp only [emit,volume,plus,cells_append,cells_rename,one_mul]
  omega

theorem composeWork_le (hx : WellFormed n x) (hy : WellFormed n y)
    (h : extent n (compose n x y) ≤ 2^w) :
    composeWork w n x y ≤ (emit (compose n x y)).work * recordPrice w := by
  have ha := (compose_extent n x y).1.trans h
  have hb := (compose_extent n x y).2.trans h
  have hn : 2*n ≤ 2^w := (Nat.le_add_right _ _).trans ha
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2 (shiftWork_le _ _ hn (InRange.mono hx ha)))
    (shiftWork_le _ _ hn (InRange.mono hy hb))).trans
  simp only [emit,volume,compose,cells_append,cells_rename,one_mul]
  ring_nf
  omega

theorem dyadicWork_le (k : ℕ) (hx : WellFormed n x) (h : extent n (dyadic n x k) ≤ 2^w) :
    dyadicWork w n k x ≤ (emit (dyadic n x k) 5).work * recordPrice w := by
  have ha := (dyadic_extent n k x).trans h
  have hn : 2*n ≤ 2^w := (Nat.le_add_right _ _).trans ha
  apply (Nat.add_le_add (Nat.mul_le_mul_left (2^k) (shiftWork_le _ _ hn (InRange.mono hx ha)))
    (shiftWork_le _ _ hn ((hx.cycles k).mono ha))).trans
  simp only [emit,volume_dyadic,cycles,cells_repeat,cells_append,cells_rename]
  ring_nf
  omega

end QLDPCEncoding.FastLine.NumericRows
