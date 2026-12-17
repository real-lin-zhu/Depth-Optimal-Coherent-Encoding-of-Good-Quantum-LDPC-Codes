import QLDPCEncoding.ForestCost

namespace QLDPCEncoding.AdditiveFFT
open Finset

/-- Number of task descriptors visited by the interval traversal.
This includes terminal rows and early exits. -/
def descriptorCount (m L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n+1, d, k =>
    1 + ((nodeSchedule m L d k).map fun x =>
      if x.stop then 1 else descriptorCount m L n x.dim x.cap).sum

namespace EvalTree
noncomputable section
variable {m L B q n : ℕ} {D : ℝ} {t : Task} {K : Type} [Fintype K] [DecidableEq K]

theorem descriptorCount_le (a : EvalTree m L D t n) :
    descriptorCount m L n t.dim t.cap ≤ a.internal Task.volume + a.leaves := by
  induction a with
  | leaf t =>
    rw [descriptorCount,internal,leaves,zero_add]
    exact Nat.one_le_two_pow
  | @split t n s cs ih =>
    rw [descriptorCount,← s.schedule,List.map_map,← rowSum s.visit.unique,visitAll,internal,leaves,
      add_assoc,← sum_add_distrib]
    refine Nat.add_le_add Nat.one_le_two_pow (sum_le_sum fun i _ => ?_)
    apply le_trans _ (ih i)
    change (if s.stop i then 1 else descriptorCount m L n (s.children i).dim
      (s.children i).cap) ≤ descriptorCount m L (if s.stop i then 0 else n) _ _
    by_cases h : s.stop i <;> simp [h,descriptorCount]

def countStage (m L B : ℕ) (xs : List TaskCode) :=
  (xs.map fun x => descriptorCount m L B x.dim x.cap).sum

theorem countStage_le (s : Settings m L B q D) (o : VisitOrder K) {t : K → Task}
    (a : ∀ i, EvalTree m L D (t i) B) :
    countStage m L B (o.items.map (codeOf t)) ≤ B * volume t + volume (nextFamily a).task := by
  rw [countStage,List.map_map,← rowSum o.unique,visitAll]
  unfold volume
  rw [(nextFamily a).width]
  change _ ≤ B * volume t + Fintype.card (Σ i, (a i).boundary.dst.carrier)
  rw [Fintype.card_sigma,volume,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => (descriptorCount_le (a i)).trans ?_
  rw [boundaryWidth]
  apply Nat.add_le_add_right
  have h₁ := (a i).internalVolume
  have h₂ := mul_le_mul_of_nonneg_right s.hb (Nat.cast_nonneg (t i).volume)
  have h : ((a i).internal Task.volume : ℝ) ≤ B*((t i).volume : ℝ) := by
    apply le_of_mul_le_mul_left _ s.pos
    linarith [mul_nonneg s.pos.le (Nat.cast_nonneg ((a i).internal Task.volume) : (0:ℝ) ≤ _)]
  exact_mod_cast h

def countPlan (m L B : ℕ) : ℕ → List TaskCode → ℕ
  | 0, xs => xs.length
  | r+1, xs =>
    countStage m L B xs + countPlan m L B r
      (xs.flatMap fun x => frontierScan m L B x.dim x.cap)

theorem countPlan_le (s : Settings m L B q D) (r : ℕ) (o : VisitOrder K)
    (t : K → Task) (h : ∀ i, Ready m L B q r D (t i)) :
    countPlan m L B r (o.items.map (codeOf t)) ≤ (2*B+1)*volume t := by
  induction r generalizing K with
  | zero =>
    rw [countPlan,List.length_map,visitLength]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega))
    calc
      _ = ∑ _i : K, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_two_pow
  | succ r ih =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    have he : (o.items.map (codeOf t)).flatMap
        (fun x => frontierScan m L B x.dim x.cap) =
        (nextOrder a o).items.map (codeOf (nextFamily a).task) := by
      rw [List.flatMap_map]
      exact (nextOrder_eq a o).symm
    rw [countPlan,he]
    apply (Nat.add_le_add (countStage_le s o a) (ih (nextOrder a o) _
      (familyReady a h))).trans
    have hs := familyShrink a s h
    nlinarith only [hs,Nat.mul_le_mul_left B hs]

end
end EvalTree
end QLDPCEncoding.AdditiveFFT
