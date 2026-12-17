import QLDPCEncoding.Frontier

namespace QLDPCEncoding.AdditiveFFT.EvalTree
noncomputable section
open Finset

/-- Use L intervals. Early terminal tasks rejoin at the next boundary.
Only a factor two saving per interval is needed for linear leaf cost. -/
structure Settings (m L B q : ℕ) (D : ℝ) : Prop where
  hm : 1 ≤ m
  hl : 22 ≤ L
  hL : L ≤ m
  hp : 2^L ≤ 4*m
  hpow : m ≤ 2^L
  hlog : Real.log m ≤ L
  hc : Real.log (576*4^20) ≤ L
  hD : 128 * Real.sqrt m * L ≤ D
  hd : 8 ≤ D
  hb : 1 ≤ D/(16*m)*B
  hq : 0 < q

variable {m L B q r : ℕ} {D : ℝ} {t : Task}

def Ready (m L B q r : ℕ) (D : ℝ) (t : Task) : Prop :=
  t.dim ≤ m ∧ 1 < t.dim - r*B*(10*L+1) ∧
  (t.cap : ℝ) ≤ ((t.dim - r*B*(10*L+1) : ℕ):ℝ)/2-D/2 ∧
  2*(t.volume : ℝ) ≤ D/(16*m)*q

theorem Settings.pos (s : Settings m L B q D) : 0 < D/(16*m) := by
  have := s.hm
  have : 0 < D := lt_of_lt_of_le (by norm_num) s.hd
  positivity

theorem Ready.first (h : Ready m L B q (r+1) D t) :
    1 < t.dim - B*(10*L+1) ∧
    (t.cap : ℝ) ≤ ((t.dim - B*(10*L+1) : ℕ):ℝ)/2-D/2 := by
  unfold Ready at h
  rw [Nat.succ_mul r,add_mul] at h
  refine ⟨by omega,h.2.2.1.trans ?_⟩
  gcongr
  omega

theorem Ready.next (h : Ready m L B q (r+1) D t) (a : EvalTree m L D t B)
    (i : a.frontier.labels.carrier) : Ready m L B q r D (a.frontier.task i) := by
  obtain ⟨hc,hd,he⟩ := a.frontierShape i
  unfold Ready at h
  rw [Nat.succ_mul r,add_mul] at h
  refine ⟨hd.trans h.1,by omega,(Nat.cast_le.mpr hc).trans (h.2.2.1.trans ?_),?_⟩
  · exact sub_le_sub (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)) le_rfl
  · apply le_trans _ h.2.2.2
    unfold Task.volume
    gcongr; norm_num

theorem shrink (s : Settings m L B q D) (a : EvalTree m L D t B)
    (ht : t.dim ≤ m) (h : B*(10*L+1) < t.dim) : 2*a.leaves ≤ t.volume := by
  have hb : B ≤ m := (Nat.le_mul_of_pos_right B (by omega)).trans (h.le.trans ht)
  have hb' : 0 < B := by
    by_contra! hn
    have := s.hb
    rw [show B = 0 by omega] at this
    norm_num at this
  have hw : 10*L+1 ≤ m := (Nat.le_mul_of_pos_left _ hb').trans (h.le.trans ht)
  have hm : 2 ≤ m := by have := s.hl; omega
  have hp : m^10 ≤ 2^(10*L) := by
    rw [Nat.mul_comm 10,pow_mul]
    exact Nat.pow_le_pow_left s.hpow _
  have hf : (B : ℝ)*directFraction m L ≤ 1/6 := by
    unfold directFraction
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have ha : B * (10*L+1) * m^3 * 6 ≤ 2^(10*L) := by
      calc
        _ ≤ m * m * m^3 * 6 := by gcongr
        _ ≤ m * m * m^3 * m^5 := by
          apply Nat.mul_le_mul_left
          exact le_trans (by norm_num : 6 ≤ 2^5) (Nat.pow_le_pow_left hm _)
        _ = m^10 := by ring
        _ ≤ _ := hp
    push_cast
    rw [mul_assoc B] at ha
    exact_mod_cast ha
  have hx : Real.exp (-2*(D/(16*m))*B) ≤ 1/3 := by
    rw [show -2*(D/(16*m))*B = -(2*(D/(16*m)*B)) by ring,Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by norm_num; linarith [s.hb,Real.add_one_le_exp (2*(D/(16*m)*B))])
  have hh : leafRate m L D B ≤ 1/2 := by unfold leafRate; linarith
  have hl := (a.leafVolume (by linarith [s.hd]) h.le).trans
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  have : 2*(a.leaves : ℝ) ≤ t.volume := by linarith
  exact_mod_cast this

end
end QLDPCEncoding.AdditiveFFT.EvalTree
