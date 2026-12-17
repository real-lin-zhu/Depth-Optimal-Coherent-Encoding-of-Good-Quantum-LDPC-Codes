import QLDPCEncoding.QuotientCircuit
import QLDPCEncoding.DyadicGap

namespace QLDPCEncoding.FastLine
open DegreeCorrection
noncomputable section

theorem seedBound (s m L : ℕ) (hs : 1 ≤ s)
    (he : L = Nat.clog 2 (m+2)) (hc : Fintype.card (FreeSeed.seed s) ≤ 2*m) :
    2*((s-1)*Nat.log 2 (Fintype.card (FreeSeed.seed s))+1) ≤ 16*L^2 := by
  obtain ⟨h,hl,_⟩ := AdditiveFFT.logFacts he
  have h₁ := Nat.log_monotone (b := 2) (show Fintype.card (FreeSeed.seed s) ≤ 2^(L+1) by
    rw [pow_succ]; omega)
  rw [Nat.log_pow (by decide : 1 < 2)] at h₁
  have h₂ := FreeSeed.size s hs
  have h₃ : s < 2^s := Nat.lt_two_pow_self
  have h₄ := Nat.mul_le_mul (show s-1 ≤ L+2 by omega) h₁
  nlinarith

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Nonempty I] (E : Subgroup G) [E.Normal]
local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _
local instance : Fintype E := Fintype.ofFinite _

def LineBound (G I : Type) [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (d i f depth : ℕ) : Prop :=
  ∀ M : (Matrix I I (MonoidAlgebra Bit G))ˣ, reduce I G M.val = 1 →
    (translationTerms M.val).length ≤ d →
    Realized M i (factor d*(Fintype.card I*Fintype.card G*f)) (factor d*depth)

theorem baseCircuit (two : ∀ g : E, g ^ 2 = 1)
    (s m d : ℕ) (e : (G ⧸ E) ≃* FreeSeed.seed s)
    (hcard : Fintype.card E = 2^m) (hs : 1 ≤ s) (hm : 2^256 ≤ m)
    (hc : Fintype.card (FreeSeed.seed s) ≤ 2*m) (hr : 2*Fintype.card I ≤ m) :
    ∃ f : ℕ, (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 ∧
      f < m ∧ LineBound G I d 0 f m := by
  let L := Nat.clog 2 (m+2)
  obtain ⟨hl,k,hgap,hu,hz⟩ := dyadicGap m L hm rfl
  obtain ⟨j,hj,hp⟩ := freeReducedPeriod E s e I
  have hj' := hj.trans (seedBound s m L hs rfl hc)
  have h := (Nat.mul_le_mul_right (2^(k+1)) hj').trans_lt hz
  have hsize : Fintype.card (I × (G ⧸ E)) ≤ m^2 := by
    rw [Fintype.card_prod,Fintype.card_congr e.toEquiv]
    exact (Nat.mul_le_mul_left _ hc).trans ((le_of_eq (by ring :
      Fintype.card I*(2*m) = 2*Fintype.card I*m)).trans ((Nat.mul_le_mul_right m hr).trans_eq
        (pow_two _).symm))
  refine ⟨2^j*2^(k+1),?_,h,fun M hn ht => ?_⟩
  · have h' : (2:ℝ)^j ≤ 16*L^2 := by exact_mod_cast hj'
    push_cast
    exact (mul_le_mul h' hu (by positivity) (by positivity)).trans_eq (by unfold L; ring)
  · exact (realizedKernel E two M m k d hcard
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^j)).trans_lt h) hgap
      (by unfold L at hl; omega) hsize ht).1 j (hp _ hn) h.le

end
end QLDPCEncoding.FastLine
