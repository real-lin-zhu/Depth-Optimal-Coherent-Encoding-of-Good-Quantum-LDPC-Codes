import QLDPCEncoding.EvaluationParameters

namespace QLDPCEncoding.AdditiveFFT

def intervalRounds (m k : ℕ) := (32*m-1)/(m-2*k)+1

theorem intervalRounds_eq {m k : ℕ} (h : 2*k < m) :
    intervalRounds m k = intervalLength m ((m:ℝ)/2-k) := by
  have hd : 0 < m-2*k := by omega
  have hr : 0 < (m:ℝ)/2-k := by
    have : 2*(k:ℝ) < m := by exact_mod_cast h
    linarith
  have hm : 0 < m := by omega
  have test (n : ℕ) :
      intervalRounds m k ≤ n ↔ intervalLength m ((m:ℝ)/2-k) ≤ n := by
    rw [intervalRounds,intervalLength,Nat.ceil_le,Nat.add_one_le_iff,
      Nat.div_lt_iff_lt_mul hd,div_le_iff₀ (by positivity),← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    have h₁ : 32*m-1 < n*(m-2*k) ↔ 32*m ≤ n*(m-2*k) := by omega
    rw [h₁,← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le]
    push_cast
    constructor <;> intro he <;> linarith
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

theorem integerParameters {m k L : ℕ} (hm : 1 ≤ m) (hl : 64 ≤ L)
    (hL : L = Nat.clog 2 (m+2)) (hD : 128*Real.sqrt m*L ≤ (m:ℝ)/2-k) :
    let B := intervalRounds m k
    let D := (m:ℝ)/2-k
    EvalTree.Settings m L B (2^m) D ∧ B*L^3 ≤ m ∧ B^2*L^2 ≤ m ∧ D/(16*m)*B ≤ 2 := by
  have h : 2*(k:ℝ) < m := by
    have : 0 < 128*Real.sqrt m*L := by positivity
    linarith
  rw [intervalRounds_eq (by exact_mod_cast h : 2*k < m)]
  exact parameters hm hl hL rfl hD

end QLDPCEncoding.AdditiveFFT
