import QLDPCEncoding.CacheCount

namespace QLDPCEncoding.AdditiveFFT
open EvalTree Finset

/-- One charge per child for the parallel layer reads. This includes the
length check, the list access and the two references to the cached pass.
Endpoint conversion and pointer representation are charged separately. -/
def layerReads (depth length : ℕ) := 1+depth*(2*length+3)

def passReads (L B : ℕ) :=
  let d := downDepth L B
  let e := B*combineDepth L
  layerReads d d + layerReads e e

def CompiledTree.passWork (L B : ℕ) : {t : Task} → CompiledTree t → ℕ → ℕ
  | _,c,n =>
    let a := c.cachedPrepare L n
    let b := c.cachedReturn L n
    let localWork := layerReads (downDepth L B) a.2.layers.length +
      layerReads (B*combineDepth L) b.2.layers.length +
      3*(a.2.layers.flatten.length+b.2.layers.flatten.length)
    localWork + match c with
    | .leaf _ => 0
    | .split s cs =>
      (s.visit.items.map fun i => passWork L B (cs i) (if s.stop i then 0 else n-1)).sum
termination_by structural _ c _ => c

variable {t : Task} {m L B n : ℕ} {D : ℝ}

theorem CompiledTree.Matches.passWork_le {c : CompiledTree t} {e : EvalTree m L D t n}
    (h : c.Matches e) (hn : n ≤ B) :
    c.passWork L B n ≤ passReads L B*c.cacheRows +
      (n+1)*(3*(e.preparation+e.recombination)) := by
  induction h with
  | leaf =>
    change layerReads (downDepth L B) 0 + layerReads (B*combineDepth L) 0 +
      3*(0+0)+0 ≤ passReads L B * 1 + (0+1)*(3*(0+0))
    simp only [passReads,layerReads,mul_one,add_zero,mul_zero]
    gcongr <;> omega
  | @split t n s cs a b v u ys ht ih =>
    let c := CompiledTree.split (s.program a b v u) ys
    let e := EvalTree.split (n := n) s cs
    have hc : c.Matches e := .split a b v u ht
    obtain ⟨p,hp,hg,_,ha⟩ := EvalTree.descent hc
    obtain ⟨r,hr,hj,_,hb⟩ := EvalTree.ascent hc
    have h₁ : p.prog.layers.length ≤ downDepth L B :=
      hp.trans (Nat.mul_le_mul_right _ hn)
    have h₂ : r.prog.layers.length ≤ B*combineDepth L :=
      hr.trans (Nat.mul_le_mul_right _ hn)
    have hs : (∑ i, (ys i).passWork L B (if s.stop i then 0 else n)) ≤
        passReads L B*(∑ i, (ys i).cacheRows) +
        (n+1)*(3*((∑ i, (cs i).preparation)+(∑ i, (cs i).recombination))) := by
      rw [← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have hi : (if s.stop i then 0 else n) ≤ n := by split <;> omega
      exact (ih i (by omega)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.succ_le_succ hi)) _)
    have hx : (∑ i, (cs i).preparation)+(∑ i, (cs i).recombination) ≤
        e.preparation+e.recombination := by
      simp only [e,EvalTree.preparation,EvalTree.recombination]
      omega
    have hy := hs.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hx)) _)
    change c.passWork L B (n+1) ≤ passReads L B*c.cacheRows +
      (n+1+1)*(3*(e.preparation+e.recombination))
    rw [passWork.eq_def]
    dsimp only
    rw [cachedPrepare_eq,cachedReturn_eq,ha,hb]
    have hl : layerReads (downDepth L B) p.prog.layers.length +
        layerReads (B*combineDepth L) r.prog.layers.length ≤ passReads L B := by
      unfold passReads layerReads
      dsimp only
      gcongr
    change _ + 3*(p.prog.gates+r.prog.gates) +
      (s.visit.items.map fun i => (ys i).passWork L B (if s.stop i then 0 else n)).sum ≤
      passReads L B*(1+(s.visit.items.map fun i => (ys i).cacheRows).sum) + _
    rw [← rowSum s.visit.unique,← rowSum s.visit.unique,visitAll,hg,hj,
      Nat.succ_mul (n+1),mul_add (passReads L B),mul_one]
    change layerReads _ p.prog.layers.length + layerReads _ r.prog.layers.length + _ + _ ≤ _
    omega

end QLDPCEncoding.AdditiveFFT
