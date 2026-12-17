import QLDPCEncoding.SeedMeter

namespace QLDPCEncoding.BinaryKernelElimination
variable {n k : ℕ}

theorem eliminate_lower (row : Word n) (v : Columns n k) :
    k ≤ (eliminate row v).size + 1 := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [eliminate]
    split
    · exact Nat.le_succ _
    · exact le_rfl

theorem reduce_lower (rs : List (Word n)) (s : State n) :
    s.size ≤ (reduce rs s).size + rs.length := by
  induction rs generalizing s with
  | nil => exact le_rfl
  | cons r rs ih =>
    have h : s.size ≤ (step s r).size + 1 := eliminate_lower r s.columns
    rw [List.length_cons,← Nat.add_assoc]
    exact h.trans (Nat.add_le_add_right (ih (step s r)) 1)

end QLDPCEncoding.BinaryKernelElimination

namespace QLDPCEncoding.AddressLevel
open AddressOps.Edge BinaryKernelElimination ExpandingTowerLevel
attribute [local instance] AddressLevel.eqX

theorem basis_lower {I C : Type} {a c : ℕ} (B : AddressLevel I)
    (u : Fin a ≃ I) (w : Fin c ≃ C) (P : Matrix C I Bit) (ha : 2*c+1 ≤ a) :
    B.n ≤ (basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P).size := by
  let T := basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P
  have h : a*B.n ≤ T.size + 2*(c*B.n) := by
    unfold T basis
    rw [(kernelScan_spec _).1]
    simpa only [rows,List.length_map,List.length_finRange,initial,kernelColumns]
      using reduce_lower (rows B.ops (B.edgeIndices u) (B.checkIndices w) B.label P)
        (initial (a*B.n))
  have hb := Nat.mul_le_mul_right B.n ha
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hb
  change B.n ≤ T.size
  omega

theorem extend_lower {I C : Type} {a c : ℕ} (B : AddressLevel I)
    (u : Fin a ≃ I) (w : Fin c ≃ C) (P : Matrix C I Bit) (ha : 2*c+1 ≤ a) :
    2^B.n ≤ (B.extend u w P).n := by
  let T := basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P
  change 2^B.n ≤ 2^T.size*B.n
  have hp : 0 < B.n := by
    have := B.order.symm B.ops.unit
    exact Nat.zero_lt_of_lt this.isLt
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (basis_lower B u w P ha)).trans
    (Nat.le_mul_of_pos_right _ hp)

end QLDPCEncoding.AddressLevel
