import QLDPCEncoding.ProjectedLength
import QLDPCEncoding.RecursiveProgram
import QLDPCEncoding.TowerInverse

namespace QLDPCEncoding.FastLine
noncomputable section
variable {I X G : Type} [Fintype I] [Fintype X]

def LineEstimate (d i : ℕ) (cost : Terms I X → Cost) : Prop :=
  ∃ m f : ℕ, 2^256 ≤ m ∧ m ≤ Nat.log 2 (Fintype.card X) ∧ f < m ∧
    (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 ∧
    ∀ ts : Terms I X, ts.length ≤ d →
      let n := Fintype.card I * Fintype.card X
      WorkTrace 80 i n (cost ts) ∧
      (cost ts).gates ≤ factor (allowance d i)*(n*f) ∧
      (cost ts).depth ≤ factor (allowance d i)*m

def Call.Sized (d level : ℕ) (cost : Terms I X → Cost) : Call I X → Prop
  | .seed bound => level = 0 ∧ 0 < bound ∧ ∀ m, Fintype.card X ≤ m →
      bound ≤ 16*(Nat.clog 2 (m+2))^2
  | .recurse _ => ∃ i, level = i+1 ∧ LineEstimate d i cost

variable [DecidableEq I] [DecidableEq X] {r : ℕ}

theorem Call.measure (a : Call I X) (cost : Terms I X → Cost)
    (rows : Fin r ≃ I) (p : G → X) (d level m L z q : ℕ)
    (hx : Fintype.card X ≤ m) (he : L = Nat.clog 2 (m+2)) (hl : 256 ≤ L)
    (hz : 1 ≤ z) (hs : 16*L^2*z < m) (ha : a.Sized d level cost)
    (l h : Cost) (u : Terms I G → Cost)
    (hu : ∀ ts, ts.length ≤ d → (u ts).work = 0 ∧
      (u ts).gates ≤ d*(Fintype.card (I × X)*q) ∧ (u ts).depth ≤ d)
    (lo : Small m (Fintype.card (I × X)*q) z l)
    (hi : Small m (Fintype.card (I × X)*q) z h) :
    ∃ f : ℕ, f < m ∧ f ≤ 16*L^2*z ∧
      ∀ ts : Terms I G, ts.length ≤ d →
        let n := Fintype.card (I × X)*q
        let c := correctionCost n (u ts) l (a.trial cost rows p ts n q z (u ts)) h
        WorkTrace 80 level n c ∧ c.gates ≤ factor (allowance d level)*(n*f) ∧
        c.depth ≤ factor (allowance d level)*m := by
  cases a with
  | seed bound =>
    obtain ⟨rfl,hpos,hb⟩ := ha
    let w := 2^Nat.log 2 bound
    have hw : w ≤ 16*L^2 := (Nat.pow_log_le_self _ hpos.ne').trans (by rw [he]; exact hb _ hx)
    have hf := Nat.mul_le_mul_right z hw
    refine ⟨w*z,hf.trans_lt hs,hf,?_⟩
    intro ts ht
    obtain ⟨e,g,b⟩ := hu ts ht
    exact firstSized (u ts) l h lo hi e g b (Nat.two_pow_pos _) hz (hf.trans hs.le)
  | recurse run =>
    obtain ⟨i,rfl,m₀,f,_,hm,hf,_,hc⟩ := ha
    have h₁ := (AdditiveFFT.logFacts (m := m) (L := L) he).1
    have h₂ := Nat.log_monotone (b := 2) (show Fintype.card X ≤ 2^L by omega)
    rw [Nat.log_pow (by decide : 1 < 2)] at h₂
    have h₃ : m₀ ≤ 16*L^2 := by nlinarith
    have h₄ := Nat.mul_le_mul_right z (show 1+f ≤ 16*L^2 by omega)
    refine ⟨(1+f)*z,h₄.trans_lt hs,h₄,?_⟩
    intro ts ht
    obtain ⟨e,g,b⟩ := hu ts ht
    obtain ⟨hw,hg,hd⟩ := hc _ ((AddressBlocks.down_length rows p ts).trans ht)
    rw [← Fintype.card_prod] at hw hg
    let D := allowance d (i+1)
    have hd₀ : d ≤ D := Nat.le_add_right _ _
    have hd₁ : factor (allowance d i) ≤ D := Nat.le_add_left _ _
    have hdep : z*(cost (AddressBlocks.down rows p ts)).depth ≤ D*m := by
      apply (Nat.mul_le_mul_left _ hd).trans
      rw [mul_left_comm]
      exact Nat.mul_le_mul hd₁ ((mul_comm _ _).le.trans ((Nat.mul_le_mul_right _ h₃).trans hs.le))
    have hgate : (cost (AddressBlocks.down rows p ts)).gates ≤ D*Fintype.card (I × X)*f :=
      hg.trans (by rw [mul_assoc]; gcongr)
    have hz' : z ≤ m := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*L^2)).trans hs.le
    obtain ⟨w,g',d'⟩ := nextSized (u ts) l h _ lo hi e
      (g.trans (Nat.mul_le_mul_right _ hd₀)) (b.trans hd₀) hz hz' hw.bound hgate hdep
    exact ⟨w,g'.trans_eq (by ring),d'⟩

end
end QLDPCEncoding.FastLine
