import QLDPCEncoding.RankAccess

namespace QLDPCEncoding.AdditiveFFT
open EvalTree VisitIndex

variable {m L n : ℕ} {D : ℝ} {t : Task}

def rankWidth (m : ℕ) := 25*m+3

theorem rankWidth_fits (m : ℕ) : m^25 ≤ 2^rankWidth m := by
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 25).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold rankWidth; omega)

def pathReads (m n : ℕ) := 1+n*(m^25+3)

theorem CompiledTree.Matches.access {c : CompiledTree t} {a : EvalTree m L D t n}
    (h : c.Matches a) (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hL : L ≤ m) :
    Nonempty (Access c.visits (pathReads m n) (rankWidth m)) := by
  induction h with
  | leaf =>
    rw [CompiledTree.visits]
    exact ⟨(Access.linear _ (rankWidth m)).increase (by simp [CompiledTree.frontier,pathReads])⟩
  | @split t n s cs a b v u ys _ ih =>
    let z := fun i => Classical.choice (ih i)
    let f := fun i => (z i).increase (extra := pathReads m n) (by
      unfold pathReads
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_right _ (by split <;> omega))
    let x := (Access.linear s.visit (rankWidth m)).increase (s.visit_polynomial hm hl hL)
    exact ⟨(x.joined (p := fun i => (ys i).frontier.order) (b := fun i => (ys i).visits)
      f (by unfold rankWidth; omega) ((s.visit_polynomial hm hl hL).trans (rankWidth_fits m))).increase (by unfold pathReads; rw [Nat.succ_mul n]; omega)⟩

theorem pathReads_le (hm : 4 ≤ m) (hn : n ≤ m) : pathReads m n+3 ≤ m^28 := by
  have hx := Nat.mul_le_mul_right (m^25+3) hn
  have ht : m ≤ m^26 := Nat.le_self_pow (by decide) _
  have ha : 1 ≤ m^26 := Nat.one_le_pow _ _ (by omega)
  have he := Nat.mul_le_mul_right (m^26) (Nat.pow_le_pow_left hm 2)
  rw [← pow_add,show 2+26 = 28 from rfl] at he
  rw [Nat.mul_add m,← pow_succ',show 25+1 = 26 from rfl] at hx
  unfold pathReads
  omega

end QLDPCEncoding.AdditiveFFT
