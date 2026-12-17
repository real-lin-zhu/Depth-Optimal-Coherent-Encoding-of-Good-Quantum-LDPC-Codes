import QLDPCEncoding.NodeLayers

namespace QLDPCEncoding.AdditiveFFT

def classAccess (L : ℕ) :=
  let n := 10*L+1
  let d := 12*n+12
  let e := 2*(L*(L+1))+5
  2*n + d*(n*(d+2)) + e*(n*(e+2))

/-- One cache write and one completeness check per class, followed by
the two layer scans used in assembleClasses. -/
theorem classAccess_covers {L n : ℕ} (hn : n ≤ 10*L+1)
    {X Y : Fin n → Type}
    (a : ∀ i, List (List (CNOT (X i)))) (b : ∀ i, List (List (CNOT (Y i)))) :
    2*n + (readClasses a (12*(10*L+1)+12)).work +
      (readClasses b (2*(L*(L+1))+5)).work ≤ classAccess L := by
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hn)
    (readClasses_spec a _).2) (readClasses_spec b _).2).trans
  unfold classAccess
  dsimp only
  gcongr

theorem degreeAccess {L k : ℕ} {X Y : Degree (Fin (10*L)) k → Type}
    (a : ∀ i, List (List (CNOT (X i)))) (b : ∀ i, List (List (CNOT (Y i)))) :
    2*Fintype.card (Degree (Fin (10*L)) k) +
      (readClasses a (12*(10*L+1)+12)).work +
      (readClasses b (2*(L*(L+1))+5)).work ≤ classAccess L := by
  rw [show Fintype.card (Degree (Fin (10*L)) k) =
    min (Fintype.card (Fin (10*L))) k + 1 from Fintype.card_fin _]
  exact classAccess_covers (by rw [Fintype.card_fin]; omega) a b

theorem classAccess_le {L m : ℕ} (hl : L ≤ m) (hm : 4 ≤ m) :
    classAccess L ≤ m^16 := by
  let n := 10*L+1
  let d := 12*n+12
  let e := 2*(L*(L+1))+5
  have hn : n ≤ m^3 := by
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 2)
    unfold n
    rw [pow_succ]
    omega
  have hd : d+2 ≤ m^5 := by
    have := Nat.mul_le_mul_right (m^3) (Nat.pow_le_pow_left hm 2)
    unfold d
    rw [show 5 = 2+3 from rfl,pow_add]
    have h : 4^3 ≤ m^3 := Nat.pow_le_pow_left hm 3
    omega
  have he : e+2 ≤ m^4 := by
    have h := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hm 2)
    unfold e
    rw [show 4 = 2+2 from rfl,pow_add]
    nlinarith
  have bound (x : ℕ) (hx : x+2 ≤ m^5) : x*(n*(x+2)) ≤ m^13 := by
    apply (Nat.mul_le_mul (show x ≤ m^5 by omega) (Nat.mul_le_mul hn hx)).trans_eq
    rw [← pow_add,← pow_add]
  have h₁ := bound d hd
  have h₂ := bound e (he.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₃ := hn.trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 13))
  have hh := Nat.mul_le_mul_right (m^13) (Nat.pow_le_pow_left hm 3)
  rw [← pow_add,show 3+13 = 16 from rfl] at hh
  change 2*n+d*(n*(d+2))+e*(n*(e+2)) ≤ _
  omega

end QLDPCEncoding.AdditiveFFT
