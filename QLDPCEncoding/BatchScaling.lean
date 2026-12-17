import QLDPCEncoding.CachedBatch

namespace QLDPCEncoding.AdditiveFFT.Suffix

theorem mergeBound_le {a b p D : ℕ} (hab : b+a ≤ 2^p) (hd : 2^p+1 ≤ D) :
    mergeBound a b p ≤ 1600*D^4 := by
  have hp : p ≤ D := Nat.lt_two_pow_self.le.trans (by omega)
  have ha : a ≤ D := by omega
  have hb : b ≤ D := by omega
  have ht : 2^p ≤ D := by omega
  have h₁ : 1 ≤ D := by omega
  have h₂ : D ≤ D*D := Nat.le_mul_of_pos_left _ h₁
  have h₃ : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ h₁
  have h₄ : D*D*D ≤ D*D*D*D := Nat.le_mul_of_pos_right _ h₁
  have hc : componentBound a b p ≤ 40*D^4 := by
    unfold componentBound
    calc
      _ ≤ 20*D^4 + D*(D*(5*D+3)) + (2*(D*D)+(D*D)*(D+D+4)) := by
        have hs := sectionBudget a b D ha (by omega)
        gcongr
      _ ≤ _ := by nlinarith only [h₁,h₂,h₃,h₄]
  have hh : 12*p+12 ≤ 24*D := by omega
  unfold mergeBound
  dsimp only
  calc
    _ ≤ 40*D^4+1+24*D+24*D*D^2 +
        24*D*(1+(24*D+2)+24*D*D^2)+24*D+24*D*D^2 := by gcongr
    _ ≤ _ := by nlinarith only [h₁,h₂,h₃,h₄]

end QLDPCEncoding.AdditiveFFT.Suffix
