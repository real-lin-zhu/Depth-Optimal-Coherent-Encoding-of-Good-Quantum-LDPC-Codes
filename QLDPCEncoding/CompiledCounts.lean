import QLDPCEncoding.CompiledTree
import QLDPCEncoding.TreeCost

namespace QLDPCEncoding.AdditiveFFT

def CompiledTree.gates (up : Bool) : {t : Task} → CompiledTree t → ℕ
  | _, .leaf _ => 0
  | _, .split s cs =>
    (if up then s.restore.flatten.length else s.prepare.flatten.length) +
      (s.visit.items.map fun j => gates up (cs j)).sum

variable {m L n : ℕ} {D : ℝ} {t : Task}

theorem CompiledTree.Matches.gates {c : CompiledTree t} {e : EvalTree m L D t n}
    (h : c.Matches e) (up : Bool) :
    c.gates up = if up then e.recombination else e.preparation := by
  induction h with
  | leaf => cases up <;> rfl
  | @split t n s cs a b v u ys _ ih =>
    have he : s.visit.items.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (s.visit.all j)
    have hs := List.sum_toFinset (fun j => (ys j).gates up) s.visit.unique
    rw [he] at hs
    change (if up then (s.program a b v u).restore.flatten.length
      else (s.program a b v u).prepare.flatten.length) +
        (s.visit.items.map fun j => (ys j).gates up).sum = _
    rw [← hs]
    simp only [Transition.program,CNOT.embedLayers_gateCount]
    cases up <;> simp [EvalTree.recombination,EvalTree.preparation,ih]

theorem EvalTree.generatedCounts (e : EvalTree m L D t n) :
    (buildTree m L n t).map (fun c => (c.gates false,c.gates true)) =
      some (e.preparation,e.recombination) := by
  obtain ⟨c,h,hc⟩ := e.buildTree_spec
  rw [h,Option.map_some,hc.gates,hc.gates]
  rfl

/-- From the numeric growth conditions alone the generator succeeds and the
actual two lists of internal gates satisfy the volume bounds. -/
theorem buildTree_bounds (hm : m ≤ 2^L) (hm0 : 1 ≤ m) (hl : 22 ≤ L)
    (hL : L ≤ m) (hp : 2^L ≤ 4*m)
    (hlog : Real.log m ≤ L) (hc : Real.log (576*4^20) ≤ L)
    (hD : 128 * Real.sqrt m * L ≤ D) (hd : 8 ≤ D)
    (ht : t.dim ≤ m) (hu : 1 < t.dim - n*(10*L+1))
    (hg : (t.cap : ℝ) ≤ ((t.dim - n*(10*L+1) : ℕ):ℝ)/2-D/2) :
    ∃ c, buildTree m L n t = some c ∧ c.gates false ≤ t.volume ∧
      2*(D/(16*m))*(c.gates true : ℝ) ≤ (combineSize L : ℝ)*t.volume := by
  obtain ⟨e⟩ := growTree hm hd n t ht hu hg
  obtain ⟨c,h,he⟩ := e.buildTree_spec
  refine ⟨c,h,?_,?_⟩
  · rw [he.gates,if_neg (by decide)]
    exact (e.preparationBound hm0 hl hL hp hlog hc hD ht (by omega) hg).1
  · rw [he.gates,if_pos rfl]
    have hr := Nat.cast_le (α := ℝ) |>.mpr e.charges.2.2
    rw [Nat.cast_mul] at hr
    have hd0 : 0 ≤ D := by linarith
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left e.internalVolume (by positivity)

end QLDPCEncoding.AdditiveFFT
