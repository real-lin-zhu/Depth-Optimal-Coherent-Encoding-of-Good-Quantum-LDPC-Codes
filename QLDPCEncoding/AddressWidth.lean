import QLDPCEncoding.AddressPolynomial

namespace QLDPCEncoding.AddressLevel.Recipe
open AddressOps.Edge FreeSeed ExpandingTowerLevel
attribute [local instance] AddressLevel.eqX

/-- Only the last edge dimension contributes a new block of bits. -/
def factor {I : Type} : Recipe I → ℕ
  | .base .. => 1
  | @next _ _ a _ _ _ _ _ _ _ _ => a+1

theorem width {I : Type} (R : Recipe I) {t : ℕ} {Z : Built I} (h : R.build t = some Z) :
    Z.level.n ≤ 2^(R.factor * Z.scale) := by
  cases R with
  | base order g one =>
    rw [build] at h
    split at h
    · contradiction
    · split at h
      · cases h
        rw [factor,one_mul]
        exact Nat.lt_two_pow_self.le
      · contradiction
  | @next I C a c p k j m u w P =>
    rw [build] at h
    obtain ⟨Y,hY,rfl⟩ := Option.map_eq_some_iff.mp h
    let B := Y.level.paired k 95
    let T := basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P
    have hdim : T.size ≤ a*Y.level.n := Meter.dimension (B := B) u w P
    change 2^T.size*Y.level.n ≤ 2^((a+1)*Y.level.n)
    rw [Nat.succ_mul,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdim) Nat.lt_two_pow_self.le

theorem faceWidth {I : Type} (R : Recipe I) {t : ℕ} {Z : Built I} (h : R.build t = some Z)
    (a : ℕ) : Nat.clog 2 (a*(a*Z.level.n)) ≤ a+a+R.factor*Z.scale := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le) (R.width h)

theorem scale_next {I C : Type} {a c t : ℕ} (p : Recipe I) (k j m : ℕ)
    (u : Fin a ≃ AmplifiedSeedLabel I k)
    (w : Fin c ≃ C) (P : Matrix C (AmplifiedSeedLabel I k) Bit)
    {Z} (h : (p.next k j m u w P).build t = some Z) :
    ∃ B, p.run t = some B ∧ Z.scale = B.n := by
  rw [build] at h
  obtain ⟨Y,hY,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨Y.level,by rw [run,hY]; rfl,rfl⟩

end QLDPCEncoding.AddressLevel.Recipe
