import QLDPCEncoding.EvalTree

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

theorem inputFraction (t : Task) (m : ℕ) (D : ℝ) (ht : 0 < t.dim) (hm : t.dim ≤ m)
    (hd : 0 ≤ D) (hk : (t.cap : ℝ) ≤ t.dim / 2 - D/2) :
    (Fintype.card t.In : ℝ) ≤ t.volume * Real.exp (-2*(D/2)^2 / m) := by
  let S := (univ : Finset t.vars.carrier)
  let T := univ.filter fun x : Finset t.vars.carrier => x.card ≤ t.cap
  have hs : S.card = t.dim := card_univ
  have he : Fintype.card t.In = T.card := by
    exact Fintype.card_subtype _
  have ha : T ⊆ S.powerset := fun x _ => mem_powerset.mpr (subset_univ x)
  have h := TailEvaluation.coefficientFraction S T m D
    (by rw [hs]; exact_mod_cast ht) (by rw [hs]; exact_mod_cast hm)
    hd ha (fun x hx => by
      rw [hs]
      exact (Nat.cast_le.mpr (mem_filter.mp hx).2).trans hk)
  rw [hs] at h
  rw [he,Task.volume,Nat.cast_pow,Nat.cast_ofNat]
  exact h

theorem polynomialFactor (m L : ℕ) (hm : 1 ≤ m) (hL : L ≤ m) (h : 2^L ≤ 4*m) :
    (coefficientFactor (10*L+1) : ℝ) ≤ (576*4^20 : ℝ)*m^21 := by
  suffices coefficientFactor (10*L+1) ≤ (576*4^20)*m^21 by exact_mod_cast this
  unfold coefficientFactor
  rw [pow_succ 2 (10*L), Nat.mul_comm 10 L,pow_mul]
  calc
    _ ≤ 144*m * ((4*m)^10*2)^2 :=
      Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) _)
    _ = _ := by ring

namespace EvalTree
variable {m L n : ℕ} {D : ℝ} {t : Task}

def preparation {t : Task} {n : ℕ} : EvalTree m L D t n → ℕ
  | .leaf _ => 0
  | .split s cs => s.A.layers.flatten.length + ∑ j, preparation (cs j)

def coefficientSpace {t : Task} {n : ℕ} : EvalTree m L D t n → ℕ
  | .leaf _ => 0
  | .split s cs => Fintype.card s.preWork.carrier + Fintype.card (FamilyIn s.children) +
      ∑ j, coefficientSpace (cs j)

def recombination {t : Task} {n : ℕ} : EvalTree m L D t n → ℕ
  | .leaf _ => 0
  | .split s cs => s.B.layers.flatten.length + ∑ j, recombination (cs j)

/-- Sum actual stage charges, retaining all child inputs and charging
even the transient coefficient registers cumulatively. -/
theorem charges (tree : EvalTree m L D t n) :
    let c := tree.internal (fun x => Fintype.card x.In * coefficientFactor (10*L+1))
    tree.preparation ≤ c ∧ tree.coefficientSpace ≤ 3*c ∧
    tree.recombination ≤ combineSize L * tree.internal Task.volume := by
  induction tree with
  | leaf t => simp [preparation,coefficientSpace,recombination,internal]
  | @split t n s cs ih =>
    simp only [preparation,coefficientSpace,recombination,internal]
    refine ⟨Nat.add_le_add s.preGates (sum_le_sum fun j _ => (ih j).1),?_,?_⟩
    · rw [mul_add,mul_sum]
      apply Nat.add_le_add _ (sum_le_sum fun j _ => (ih j).2.1)
      have h : Fintype.card t.In ≤ Fintype.card t.In * coefficientFactor (10*L+1) :=
        Nat.le_mul_of_pos_right _ (by unfold coefficientFactor; positivity)
      have ht := s.preSpace
      have he := s.preOutput
      omega
    · rw [mul_add,mul_sum]
      exact Nat.add_le_add s.postGates (sum_le_sum fun j _ => (ih j).2.2)

theorem chargeVolume (tree : EvalTree m L D t n)
    (hD : 0 ≤ D) (ht : t.dim ≤ m) (hd : n*(10*L+1) < t.dim)
    (hg : (t.cap : ℝ) ≤ ((t.dim - n*(10*L+1) : ℕ):ℝ)/2-D/2) :
    (tree.internal (fun x => Fintype.card x.In * coefficientFactor (10*L+1)) : ℝ) ≤
      (coefficientFactor (10*L+1) * Real.exp (-2*(D/2)^2/m)) *
        (tree.internal Task.volume : ℝ) := by
  induction tree with
  | leaf t => simp [internal]
  | @split t n s cs ih =>
    rw [Nat.succ_mul] at hd hg
    rw [internal,internal,Nat.cast_add,Nat.cast_add,Nat.cast_mul,mul_add]
    apply add_le_add
    · have hcap := hg.trans (sub_le_sub (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)) le_rfl)
      have hf := inputFraction t m D (by omega) ht hD hcap
      apply (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)
    · rw [Nat.cast_sum,Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro j _
      obtain ⟨hc,h₁,h₂⟩ := s.shape j
      have hbudget : (if s.stop j then 0 else n)*(10*L+1) ≤ n*(10*L+1) := by
        split <;> simp
      apply ih j (by omega) (by omega)
      have hdiff : t.dim - (n*(10*L+1)+(10*L+1)) ≤
          (s.children j).dim - (if s.stop j then 0 else n)*(10*L+1) := by omega
      exact ((Nat.cast_le.mpr hc).trans hg).trans
        (sub_le_sub (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiff) (by norm_num)) le_rfl)

/-- E.10 for the physical stages of the recursion tree. The aggregate
cost includes the coefficient circuits at every internal vertex. -/
theorem preparationBound (tree : EvalTree m L D t n)
    (hm : 1 ≤ m) (hl : 22 ≤ L) (hL : L ≤ m) (hp : 2^L ≤ 4*m)
    (hlog : Real.log m ≤ L) (hc : Real.log (576*4^20) ≤ L)
    (hD : 128 * Real.sqrt m * L ≤ D)
    (ht : t.dim ≤ m) (hd : n*(10*L+1) < t.dim)
    (hg : (t.cap : ℝ) ≤ ((t.dim - n*(10*L+1) : ℕ):ℝ)/2-D/2) :
    tree.preparation ≤ t.volume ∧ tree.coefficientSpace ≤ 3*t.volume := by
  have hδ := TailEvaluation.coefficientOverhead m D L (576*4^20) 21
    (by exact_mod_cast hm) (by positivity) (by exact_mod_cast (show 1 ≤ L by omega))
    hlog (by norm_num; exact_mod_cast hl) hc hD
  have he := (mul_le_mul_of_nonneg_right (polynomialFactor m L hm hL hp)
    (Real.exp_pos (-2*(D/2)^2/m)).le).trans hδ
  have ht' := (tree.chargeVolume (le_trans (by positivity) hD) ht hd hg).trans
    ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans tree.internalVolume)
  have hb : tree.internal (fun x => Fintype.card x.In * coefficientFactor (10*L+1)) ≤
      t.volume := by exact_mod_cast ht'
  exact ⟨tree.charges.1.trans hb,tree.charges.2.1.trans (Nat.mul_le_mul_left _ hb)⟩

end EvalTree
end
end QLDPCEncoding.AdditiveFFT
