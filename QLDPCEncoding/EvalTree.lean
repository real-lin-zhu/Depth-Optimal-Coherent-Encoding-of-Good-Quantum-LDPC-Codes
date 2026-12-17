import QLDPCEncoding.TaskTransition
import QLDPCEncoding.CoefficientCost

namespace QLDPCEncoding.AdditiveFFT
noncomputable section

/-- All internal nodes carry actual circuits. Small groups stop at
the next level, while every other path uses its full split budget. -/
inductive EvalTree (m L : ℕ) (D : ℝ) : Task → ℕ → Type 1 where
  | leaf (t : Task) : EvalTree m L D t 0
  | split {t : Task} {n : ℕ} (s : Transition t m L D)
      (children : ∀ j, EvalTree m L D (s.children j) (if s.stop j then 0 else n)) :
      EvalTree m L D t (n+1)

variable {m L : ℕ} {D : ℝ}

def splitLimit (m L : ℕ) (D : ℝ) := ⌈4*(L : ℝ)/(D/(16*m))⌉₊

theorem growTree (hm : m ≤ 2^L) (hd : 8 ≤ D)
    (n : ℕ) (t : Task) (ht : t.dim ≤ m)
    (hu : 1 < t.dim - n*(10*L+1))
    (hgap : (t.cap : ℝ) ≤ ((t.dim-n*(10*L+1) : ℕ):ℝ)/2 - D/2) :
    Nonempty (EvalTree m L D t n) := by
  induction n generalizing t with
  | zero => exact ⟨.leaf _⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hu hgap
    have hg : (t.cap : ℝ) ≤ ((t.dim-10*L : ℕ):ℝ)/2 - D/2 := by
      apply hgap.trans
      gcongr
      omega
    obtain ⟨s⟩ := makeTransition t hm hd ht (by omega) hg
    refine ⟨.split s (fun j => Classical.choice ?_)⟩
    obtain ⟨hc,h₁,h₂⟩ := s.shape j
    split
    · exact ⟨.leaf _⟩
    · refine ih (s.children j) (by omega) (by omega) ?_
      have hdiff : t.dim - (n*(10*L+1)+(10*L+1)) ≤ (s.children j).dim - n*(10*L+1) := by omega
      exact ((Nat.cast_le.mpr hc).trans hgap).trans
        (sub_le_sub (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiff) (by norm_num)) le_rfl)

/-- Instantiate E.6 after the initial 3L-variable substitution.
The same proof works for each of its 2^(3L) roots. -/
theorem slicedTree (hm : m ≤ 2^L) (hm0 : 1 ≤ m) (hl : 1 ≤ L)
    (hD : 128 * Real.sqrt m * L ≤ D)
    (t : Task) (hs : t.dim + 3*L = m) (hk : D = (m : ℝ)/2 - t.cap) :
    Nonempty (EvalTree m L D t (splitLimit m L D)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hd : 8 ≤ D := by
    have h1 : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm'
    nlinarith
  have hmax : D ≤ (m:ℝ)/2 := by rw [hk]; simp
  have hp := (TailEvaluation.pathBudget m D L hm' hl' hD hmax).1
  let n := splitLimit m L D
  have hreal : ((3*L+n*(10*L+1) : ℕ):ℝ) ≤ D := by
    push_cast
    exact hp
  have he : 3*L+n*(10*L+1)+2 ≤ m := by
    have : ((3*L+n*(10*L+1)+2 : ℕ):ℝ) ≤ m := by
      rw [Nat.cast_add,Nat.cast_ofNat]
      linarith
    exact_mod_cast this
  have h : n*(10*L+1) ≤ t.dim := by omega
  apply growTree hm hd n t (by omega) (by omega)
  rw [Nat.cast_sub h]
  have hs' : ((t.dim + 3*L : ℕ):ℝ) = m := by rw [hs]
  push_cast at hreal hs' ⊢
  linarith

namespace EvalTree

/-- Sum a charge only over the nodes that actually run a combine. -/
def internal (cost : Task → ℕ) {t : Task} {n : ℕ} : EvalTree m L D t n → ℕ
  | .leaf _ => 0
  | .split _ cs => cost t + ∑ j, internal cost (cs j)

def leaves {t : Task} {n : ℕ} : EvalTree m L D t n → ℕ
  | .leaf _ => t.volume
  | .split _ cs => ∑ j, leaves (cs j)

variable {t : Task} {n : ℕ}

theorem internalZero (cost : Task → ℕ) (tree : EvalTree m L D t 0) :
    tree.internal cost = 0 := by cases tree; rfl

theorem leavesZero (tree : EvalTree m L D t 0) :
    tree.leaves = t.volume := by cases tree; rfl

theorem internalVolume (tree : EvalTree m L D t n) :
    2*(D/(16*m))*(tree.internal Task.volume : ℝ) ≤ t.volume := by
  let δ := D/(16*m)
  induction tree with
  | leaf t => simp [internal]
  | @split t n s cs ih =>
    have h : 2*δ*(∑ j, ((cs j).internal Task.volume : ℝ)) ≤
        ∑ j, ((if s.stop j then 0 else (s.children j).volume : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : s.stop j
      · have z {t : Task} {l : ℕ} (u : EvalTree m L D t l) (h : l = 0) :
            u.internal Task.volume = 0 := by subst l; exact internalZero _ _
        rw [z (cs j) (if_pos hj),if_pos hj]
        simp
      · exact (ih j).trans_eq (by rw [if_neg hj])
    have hl := s.live
    rw [Nat.cast_sum] at hl
    rw [internal,Nat.cast_add,Nat.cast_sum]
    unfold δ at h
    linarith

def directFraction (m L : ℕ) : ℝ := ((10*L+1 : ℕ):ℝ)*m^3 / 2^(10*L)

def leafRate (m L : ℕ) (D : ℝ) (n : ℕ) :=
  (n:ℝ) * directFraction m L + Real.exp (-2*(D/(16*m))*n)

theorem leafStep (n : ℕ) (hd : 0 ≤ D) :
    directFraction m L + leafRate m L D n * (1-2*(D/(16*m))) ≤
      leafRate m L D (n+1) := by
  let δ := D/(16*m)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hf : 0 ≤ directFraction m L := by unfold directFraction; positivity
  have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*δ))
    (Real.exp_pos (-2*δ*n)).le
  unfold leafRate
  rw [Nat.cast_succ,mul_add (-2*(D/(16*m))),mul_one,Real.exp_add]
  have he := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hf) hδ
  unfold δ at hx he
  linarith

theorem leafVolume (tree : EvalTree m L D t n) (hd : 0 ≤ D)
    (budget : n*(10*L+1) ≤ t.dim) :
    (tree.leaves : ℝ) ≤ leafRate m L D n * t.volume := by
  induction tree with
  | leaf t => simp [leaves,leafRate]
  | @split t n s cs ih =>
    rw [Nat.succ_mul] at budget
    have hn : 0 ≤ leafRate m L D n := by unfold leafRate directFraction; positivity
    have sum : (∑ j, ((cs j).leaves : ℝ)) ≤
        ∑ j, (((if s.stop j then (s.children j).volume else 0 : ℕ) : ℝ) +
          leafRate m L D n * ((if s.stop j then 0 else (s.children j).volume : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      have hj := (s.shape j).2.2
      have sub := ih j (by split <;> omega)
      apply sub.trans
      by_cases h : s.stop j
      · simp [h,leafRate]
      · simp [h]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum] at sum
    have he : ((∑ j, if s.stop j then (s.children j).volume else 0 : ℕ):ℝ) ≤
        directFraction m L * t.volume := by
      apply (Nat.cast_le.mpr s.leaves).trans
      have ht : t.dim - 10*L + 10*L = t.dim := by omega
      unfold directFraction Task.volume
      push_cast
      conv => rhs; rw [← ht,pow_add]
      exact le_of_eq (by field_simp)
    rw [leaves]
    apply sum.trans
    calc
      _ ≤ directFraction m L * t.volume +
          leafRate m L D n * ((1-2*(D/(16*m))) * (t.volume:ℝ)) :=
        add_le_add he (mul_le_mul_of_nonneg_left s.live hn)
      _ = (directFraction m L + leafRate m L D n * (1-2*(D/(16*m)))) * t.volume := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (leafStep n hd) (by positivity)

theorem leafSaving (tree : EvalTree m L D t n) (hd : 0 ≤ D)
    (budget : n*(10*L+1) ≤ t.dim) (hm : 1 ≤ m) (hw : 10*L+1 ≤ m)
    (hj : n ≤ m) (hpow : m ≤ 2^L) (hl : Real.log m ≤ L)
    (hδ : 4*(L:ℝ) ≤ D/(16*m)*n) :
    (tree.leaves : ℝ) ≤ (2/(m:ℝ)^5)*t.volume := by
  apply (tree.leafVolume hd budget).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : m^10 ≤ 2^(10*L) := by
    rw [Nat.mul_comm 10, pow_mul]
    exact Nat.pow_le_pow_left hpow _
  have h := TailEvaluation.leafFraction m L (D/(16*m)) (10*L) n
    (by exact_mod_cast hm) (by exact_mod_cast hw) (by exact_mod_cast hj)
    (by exact_mod_cast hp) hl hδ
  simpa only [leafRate,directFraction,Nat.cast_add,Nat.cast_one] using h

end EvalTree
end
end QLDPCEncoding.AdditiveFFT
