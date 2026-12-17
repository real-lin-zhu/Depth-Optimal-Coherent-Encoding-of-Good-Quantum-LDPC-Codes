import QLDPCEncoding.TailScaling
import QLDPCEncoding.LineBudget

namespace QLDPCEncoding.FastLine
noncomputable section
open Finset TailEvaluation TailProjection DegreeCorrection

def Small (m n z : ℕ) (c : Cost) :=
  c.work ≤ 80*n ∧ c.gates ≤ 2^72*n*z ∧ c.depth ≤ 12000*m

theorem bothSmall (m j z : ℕ) (hm : 2 ≤ m) (hj : 1 ≤ j) (hu : j ≤ m^2)
    (hl : 64 ≤ Nat.clog 2 (m+2)) (hz : 1 ≤ z) (hz' : z ≤ m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (z:ℝ)) :
    Small m (j*2^m) z (solveBudget j m z (lowSet m z).card) ∧
    Small m (j*2^m) z (solveBudget j m z (highSet m z).card) := by
  obtain ⟨l,h⟩ := tails m z hz'
  have hi : 1 ≤ m := by omega
  have a := tailSaving _ hi rfl hl hgap l.2 hz'
  have b := tailSaving _ hi rfl hl hgap h.2 hz'
  have he : (dual (highSet m z)).card = (highSet m z).card := by
    simpa using Fintype.card_congr (flip (highSet m z))
  rw [he] at b
  exact ⟨solveBounds hm hj hu rfl hl hz hz' hgap a,solveBounds hm hj hu rfl hl hz hz' hgap b⟩

def factor (d : ℕ) := 52 + 26*2^72 + 139*d

theorem firstSized {n m z p d : ℕ} (u l h : Cost)
    (a : Small m n z l) (b : Small m n z h) (hu : u.work = 0)
    (hg : u.gates ≤ d*n) (hd : u.depth ≤ d)
    (hp : 1 ≤ p) (hz : 1 ≤ z) (hm : p*z ≤ m) :
    let c := correctionCost n u l (u.power n (p*z)) h
    WorkTrace 80 0 n c ∧ c.gates ≤ factor d*(n*(p*z)) ∧ c.depth ≤ factor d*m := by
  have h₁ : 1 ≤ p*z := Nat.mul_pos hp hz
  have gate (c : Cost) (hc : Small m n z c) : c.gates ≤ 2^72*(n*(p*z)) := by
    rw [← mul_assoc]
    exact hc.2.1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp))
  have dep (c : Cost) (hc : Small m n z c) : c.depth ≤ 2^72*m :=
    hc.2.2.trans (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨.first _ _ _ _ _ _ hu a.1 b.1,firstBudget n p z (2^72) d (n*(p*z)) m u l h
    (Nat.le_mul_of_pos_right _ h₁) (h₁.trans hm) h₁ (gate l a) (gate h b) (dep l a)
    (dep h b) ?_ ?_⟩
  · exact (Nat.mul_le_mul_left _ hg).trans_eq (by ring)
  · exact (Nat.mul_le_mul hm hd).trans_eq (mul_comm _ _)

theorem nextSized {r q m z d f i : ℕ} (u l h b : Cost)
    (a : Small m (r*q) z l) (c : Small m (r*q) z h) (hu : u.work = 0)
    (hg : u.gates ≤ d*(r*q)) (hd : u.depth ≤ d) (hz : 1 ≤ z) (hm : z ≤ m)
    (hb : b.work ≤ workFactor 80 i*r) (bg : b.gates ≤ d*r*f) (bd : z*b.depth ≤ d*m) :
    let cost := correctionCost (r*q) u l
      ((((copies q b).thenDo u (r*q)).power (r*q) z).thenDo (copies q b) (r*q)) h
    WorkTrace 80 (i+1) (r*q) cost ∧
    cost.gates ≤ factor d*(r*q*z*(1+f)) ∧ cost.depth ≤ factor d*m := by
  have hx : r*q*z ≤ r*q*z*(1+f) := Nat.le_mul_of_pos_right _ (by omega)
  have gate (v : Cost) (hc : Small m (r*q) z v) :
      v.gates ≤ 2^72*(r*q*z*(1+f)) := by
    exact hc.2.1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hx)
  have dep (v : Cost) (hc : Small m (r*q) z v) : v.depth ≤ 2^72*m :=
    hc.2.2.trans (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨.next _ _ _ _ _ hu a.1 c.1 hb,recursiveBudget (r*q) z (2^72) d
    (r*q*z*(1+f)) m u (copies q b) l h ((Nat.le_mul_of_pos_right _ hz).trans hx)
    (hz.trans hm) hz (gate l a) (gate h c) (dep l a) (dep h c) ?_ ?_ ?_ bd⟩
  · exact (Nat.mul_le_mul_left z hg).trans ((le_of_eq (by ring :
      z*(d*(r*q)) = d*(r*q*z))).trans (Nat.mul_le_mul_left _ hx))
  · exact (Nat.mul_le_mul hm hd).trans_eq (mul_comm _ _)
  · change z*(q*b.gates) ≤ _
    apply (Nat.mul_le_mul_left z (Nat.mul_le_mul_left q bg)).trans
    nlinarith [Nat.zero_le (d*r*q*z)]

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Nonempty I]
variable (E : Subgroup G)
local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _
local instance : Fintype E := Fintype.ofFinite _
local notation "R" => I × (G ⧸ E)

/-- Simultaneous gate, depth and clean-space bounds on the physical
regular inverse, in units of the actual input width. -/
def Realized (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (height gates depth : ℕ) :=
  ∃ a : Cost, Implements (regularLine (M⁻¹).val) a ∧
    WorkTrace 80 height (Fintype.card I * Fintype.card G) a ∧
    a.gates ≤ gates ∧ a.depth ≤ depth

set_option maxHeartbeats 1800000 in
theorem realizedKernel (two : ∀ g : E, g ^ 2 = 1)
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (m k d : ℕ)
    (hcard : Fintype.card E = 2^m) (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (hl : 64 ≤ Nat.clog 2 (m+2)) (hr : Fintype.card R ≤ m^2)
    (hs : (translationTerms M.val).length ≤ d) :
    let n := Fintype.card I * Fintype.card G
    let z := 2^(k+1)
    let A := reduce R E (expandedRegular E M.val)
    (∀ j : ℕ, A ^ (2 ^ j : ℕ) = 1 → 2^j*z ≤ m →
      Realized M 0 (factor d*(n*(2^j*z))) (factor d*m)) ∧
    (∀ (B : Matrix R R Bit) (b : Cost) (i f : ℕ), A * B = 1 → Implements B.mulVecLin b →
      b.work ≤ workFactor 80 i * Fintype.card R → b.gates ≤ d*Fintype.card R*f → z*b.depth ≤ d*m →
      Realized M (i+1) (factor d*(n*z*(1+f))) (factor d*m)) := by
  intro n z A
  have hn : Fintype.card R * Fintype.card E = n := by
    have he := Fintype.card_congr (cosetAddressEquiv E)
    rw [Fintype.card_prod] at he
    rw [Fintype.card_prod,mul_assoc,he]
  have hz' : 1 ≤ z := by unfold z; exact Nat.succ_le_of_lt (by positivity)
  have hm : 2 ≤ m := lt_of_le_of_lt hz' hz
  obtain ⟨al,ah⟩ := bothSmall m (Fintype.card R) z hm Fintype.card_pos hr hl hz' hz.le
    (by simpa [z] using hgap)
  rw [← hcard] at al ah
  obtain ⟨a,b⟩ := kernel E two M m k hcard hz hgap
  have hg : (sparseCost M.val).gates ≤ d*(Fintype.card R * Fintype.card E) := by
    rw [hn]
    exact (Nat.mul_le_mul_right (Fintype.card G) hs).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  constructor
  · intro j hj hp
    obtain ⟨w,g,v⟩ := firstSized (sparseCost M.val) _ _ al ah rfl hg hs
      (by positivity : 0 < 2^j) hz' hp
    have hc := a j hj
    rw [Fintype.card_prod] at hc
    rw [hn] at hc w g v
    exact ⟨_,hc,w,g,v⟩
  · intro B C i f hb hc hw bg bd
    obtain ⟨w,g,v⟩ := nextSized (i := i) (sparseCost M.val) _ _ C al ah rfl hg hs hz' hz.le hw bg bd
    have H := b B C hb hc
    dsimp only at H
    rw [Fintype.card_prod] at H
    rw [hn] at H w g v
    exact ⟨_,H,w,g,v⟩

end
end QLDPCEncoding.FastLine
