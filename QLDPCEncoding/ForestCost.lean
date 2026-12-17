import QLDPCEncoding.NumericPacking

namespace QLDPCEncoding.AdditiveFFT.EvalTree
noncomputable section
open Finset
variable {m L B q r : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]

def volume (t : K → Task) := ∑ i, (t i).volume
def unitCost (L B : ℕ) := 2 + 2*(combineSize L * B)
def downDepth (L B : ℕ) := B*(12*(10*L+1)+12)
def batchDepth (L B : ℕ) := 2*(B*combineDepth L)+1

variable {t : K → Task} (a : ∀ i, EvalTree m L D (t i) B)

def nextFamily : Frontier (forestSolve a) :=
  Frontier.join fun i => (a i).frontier

def nextOrder (o : VisitOrder K) : VisitOrder (nextFamily a).labels.carrier :=
  o.join fun i => (a i).frontierOrder

theorem nextOrder_eq (o : VisitOrder K) :
    (nextOrder a o).items.map (fun i => taskCode ((nextFamily a).task i) false) =
    o.items.flatMap (fun i => frontierScan m L B (t i).dim (t i).cap) := by
  refine (VisitOrder.join_map o (fun i => (a i).frontierOrder)
    (fun i => taskCode ((a i.1).frontier.task i.2) false)).trans ?_
  exact List.flatMap_congr fun i _ => frontierScan_spec (a i)

theorem familyReady (h : ∀ i, Ready m L B q (r+1) D (t i)) :
    ∀ i, Ready m L B q r D ((nextFamily a).task i) := by
  rintro ⟨j,k⟩
  exact (h j).next (a j) k

theorem familyShrink (s : Settings m L B q D) (h : ∀ i, Ready m L B q (r+1) D (t i)) :
    2 * volume (nextFamily a).task ≤ volume t := by
  unfold volume
  rw [(nextFamily a).width]
  change 2 * Fintype.card (Σ i, (a i).boundary.dst.carrier) ≤ _
  rw [Fintype.card_sigma,mul_sum]
  apply sum_le_sum
  intro i _
  rw [boundaryWidth]
  exact shrink s _ (h i).1 (by have := (h i).first.1; omega)

omit [DecidableEq K] in
theorem familyCharges (s : Settings m L B q D) (h : ∀ i, Ready m L B q (r+1) D (t i)) :
    (∑ i, (a i).coefficientSpace) ≤ 3*volume t ∧
    (∑ i, (a i).preparation) + (2*(∑ i, (a i).recombination) + volume t) ≤
      unitCost L B * volume t := by
  have hc (i) := (a i).preparationBound s.hm s.hl s.hL s.hp s.hlog s.hc s.hD (h i).1
    (by have := (h i).first.1; omega) (h i).first.2
  unfold volume
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine ⟨sum_le_sum fun i _ => (hc i).2,sum_le_sum ?_⟩
  intro i _
  have hb : (a i).internal Task.volume ≤ B * (t i).volume := by
    have h₁ := (a i).internalVolume
    have h₂ := mul_le_mul_of_nonneg_right s.hb (Nat.cast_nonneg (t i).volume)
    have : ((a i).internal Task.volume : ℝ) ≤ B * ((t i).volume : ℝ) := by
      apply le_of_mul_le_mul_left _ s.pos
      linarith [mul_nonneg s.pos.le (Nat.cast_nonneg ((a i).internal Task.volume) : (0:ℝ) ≤ _)]
    exact_mod_cast this
  have hr := (a i).charges.2.2.trans (Nat.mul_le_mul_left _ hb)
  have hp := (hc i).1
  unfold unitCost
  rw [add_mul,mul_assoc 2 (combineSize L * B),mul_assoc (combineSize L)]
  omega

theorem packedCount (o : VisitOrder K) (s : Settings m L B q D)
    (small : ∀ i, 2*((t i).volume : ℝ) ≤ D/(16*m)*q) :
    q * (batches o t (D/(16*m)*q)).length ≤ q + 2*B*volume t := by
  let l := o.items
  let w := fun i => ((t i).volume : ℝ)
  have hw : TailEvaluation.mass w l = (volume t : ℝ) := by
    unfold TailEvaluation.mass
    rw [← rowSum o.unique,visitAll]
    simp [volume,w]
  have h := TailEvaluation.batchCount w (D/(16*m)*q) (fun i => Nat.cast_nonneg _)
    (mul_nonneg s.pos.le (Nat.cast_nonneg q)) l (fun i _ => small i)
  rw [hw] at h
  have hb := mul_le_mul_of_nonneg_right s.hb (Nat.cast_nonneg (volume t))
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ s.pos
  unfold batches
  unfold l w at h
  linarith

def gateLimit (m L B r v : ℕ) := 2*unitCost L B*v + (2*m+1)*v/2^r
def depthLimit (m L B q r v : ℕ) :=
  q*(2*m+1+r*(downDepth L B+batchDepth L B)) + 4*B*v*batchDepth L B

theorem accumulate (m L B q r v w k : ℕ) (hw : 2*w ≤ v) (hk : q*k ≤ q+2*B*v) :
    unitCost L B*v + gateLimit m L B r w ≤ gateLimit m L B (r+1) v ∧
    q*downDepth L B + depthLimit m L B q r w + q*k*batchDepth L B ≤
      depthLimit m L B q (r+1) v := by
  constructor
  · unfold gateLimit
    apply le_trans (b := 2*unitCost L B*v + (2*m+1)*w/2^r)
    · have := Nat.mul_le_mul_left (unitCost L B) hw
      nlinarith
    · apply Nat.add_le_add_left
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        (by nlinarith [Nat.mul_le_mul_left (2*m+1) hw]))
  · unfold depthLimit
    have h := Nat.mul_le_mul_right (batchDepth L B) hk
    have h' := Nat.mul_le_mul_left (2*B*batchDepth L B) hw
    nlinarith

end
end QLDPCEncoding.AdditiveFFT.EvalTree
