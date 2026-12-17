import QLDPCEncoding.FastLine
import QLDPCEncoding.TowerCost

namespace QLDPCEncoding.FastLine

/-- Work for the schedule obtained by composition. The four quotient
work arrays are a constant-factor cost at each fixed height. -/
def workFactor (c : ℕ) : ℕ → ℕ
  | 0 => 11 + 5*c
  | k+1 => 15 + 5*c + 4 * workFactor c k

def copies (q : ℕ) (b : Cost) : Cost := ⟨q*b.gates,b.depth,q*b.work⟩

/-- A record of the actual cost expressions in the two branches of
`inverse`. The tail budgets are uniform in the pivot sparsity. -/
inductive WorkTrace (c : ℕ) : ℕ → ℕ → Cost → Prop
  | first (n p z : ℕ) (u l h : Cost) (hu : u.work = 0)
      (hl : l.work ≤ c*n) (hh : h.work ≤ c*n) :
      WorkTrace c 0 n (correctionCost n u l (u.power n (p*z)) h)
  | next {k n : ℕ} {b : Cost} (q z : ℕ) (u l h : Cost) (hu : u.work = 0)
      (hl : l.work ≤ c*(n*q)) (hh : h.work ≤ c*(n*q)) (prev : b.work ≤ workFactor c k * n) :
      WorkTrace c (k+1) (n*q) (correctionCost (n*q) u l
        ((((copies q b).thenDo u (n*q)).power (n*q) z).thenDo (copies q b) (n*q)) h)

theorem WorkTrace.bound {c k n : ℕ} {a : Cost} (t : WorkTrace c k n a) :
    a.work ≤ workFactor c k * n := by
  induction t with
  | first n p z u l h hu hl hh =>
    rw [firstCost,workFactor]
    simp only [hu,mul_zero]
    nlinarith
  | @next k n b q z u l h hu hl hh ih =>
    rw [recursiveCost,workFactor]
    simp only [copies,hu,mul_zero]
    nlinarith [Nat.mul_le_mul_left q ih]

theorem WorkTrace.fits {c k r g Δ : ℕ} {a : Cost} (t : WorkTrace c k (r*g) a)
    (hr : 4*r ≤ Δ) (hc : workFactor c k + 2 ≤ 4*(Δ-1)) :
    2*(r*g) + a.work ≤ (Δ-1)*(Δ*g) := by
  apply (Nat.add_le_add_left t.bound _).trans
  simpa only [add_mul,mul_assoc] using TowerCost.borrowFits Δ r (workFactor c k) g hr hc

/-- Collect a gate or depth expression when the tail costs are bounded
by the output scale and the trial cost by that scale divided by z. -/
private theorem collect (n l h u b z a d X : ℕ)
    (hn : n ≤ X) (hl : l ≤ a*X) (hh : h ≤ a*X)
    (hu : z*u ≤ d*X) (hb : z*b ≤ d*X) (hz : 1 ≤ z) :
    52*n + 25*l + (14+40*z)*u + (5+80*z)*b + h ≤ (52 + 26*a + 139*d)*X := by
  have hu' := Nat.mul_le_mul_right u hz
  have hb' := Nat.mul_le_mul_right b hz
  simp only [add_mul,mul_assoc,one_mul] at *
  omega

theorem firstBudget (n p z a d X Y : ℕ) (u l h : Cost)
    (hn : n ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ p*z)
    (hl : l.gates ≤ a*X) (hh : h.gates ≤ a*X)
    (hl' : l.depth ≤ a*Y) (hh' : h.depth ≤ a*Y)
    (hu : p*z*u.gates ≤ d*X) (hu' : p*z*u.depth ≤ d*Y) :
    let r := correctionCost n u l (u.power n (p*z)) h
    r.gates ≤ (52 + 26*a + 139*d)*X ∧ r.depth ≤ (52 + 26*a + 139*d)*Y := by
  rw [firstCost]
  have g := collect _ _ _ _ 0 _ _ _ _ hn hl hh hu (by simp) hz
  have v := collect _ _ _ _ 0 _ _ _ _ hy hl' hh' hu' (by simp) hz
  simp only [add_mul,mul_assoc,mul_zero] at *
  omega

theorem recursiveBudget (n z a d X Y : ℕ) (u b l h : Cost)
    (hn : n ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ z)
    (hl : l.gates ≤ a*X) (hh : h.gates ≤ a*X)
    (hl' : l.depth ≤ a*Y) (hh' : h.depth ≤ a*Y)
    (hu : z*u.gates ≤ d*X) (hu' : z*u.depth ≤ d*Y)
    (hb : z*b.gates ≤ d*X) (hb' : z*b.depth ≤ d*Y) :
    let r := correctionCost n u l (((b.thenDo u n).power n z).thenDo b n) h
    r.gates ≤ (52 + 26*a + 139*d)*X ∧ r.depth ≤ (52 + 26*a + 139*d)*Y := by
  rw [recursiveCost]
  exact ⟨collect _ _ _ _ _ _ _ _ _ hn hl hh hu hb hz,
    collect _ _ _ _ _ _ _ _ _ hy hl' hh' hu' hb' hz⟩

end QLDPCEncoding.FastLine
