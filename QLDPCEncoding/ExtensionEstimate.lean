import QLDPCEncoding.CallBudget

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine

variable {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  [Nonempty X] {n r : ℕ} (T : State n) (rows : Fin r ≃ I) (a : Call I X)
  (cost : Terms I X → Cost) {d level : ℕ}
local notation "G" => Binary T.size × X

theorem estimate (ha : a.Sized d level cost) (hm : 2^256 ≤ T.size)
    (hx : Fintype.card X ≤ T.size) (hr : Fintype.card I ≤ T.size) :
    LineEstimate d level
      (budget T rows (gapIndex (Nat.clog 2 (T.size+2))) a cost) := by
  let m := T.size
  let L := Nat.clog 2 (m+2)
  let z := 2^(gapIndex L+1)
  let j := Fintype.card (I × X)
  let q := Fintype.card (Binary T.size)
  have hq : q = 2^m := (Fintype.card_congr (maskOrder m).symm).trans (by simp)
  have hn : Fintype.card I * Fintype.card G = j*q := by
    unfold j q
    rw [Fintype.card_prod,Fintype.card_prod]
    ring
  have hu : j ≤ m^2 := by
    unfold j
    rw [Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul hr hx
  have hj : 1 ≤ j := Fintype.card_pos
  obtain ⟨hl,hg,hub,hs⟩ := gapIndex_spec m L hm rfl
  have hz : 1 ≤ z := Nat.two_pow_pos _
  have hmz : z ≤ m := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*L^2)).trans hs.le
  have hgap : 256*Real.sqrt m*L ≤ (z:ℝ) := by simpa [z] using hg
  obtain ⟨lo,hi⟩ := bothSmall m j z (by unfold m; omega) hj hu (by unfold L at hl; omega)
    hz hmz hgap
  rw [← hq] at lo hi
  let u := fun ts : Terms I G => (⟨ts.length*Fintype.card G,ts.length,0⟩ : Cost)
  have hsparse (ts : Terms I G) (ht : ts.length ≤ d) :
      (u ts).work = 0 ∧ (u ts).gates ≤ d*(j*q) ∧ (u ts).depth ≤ d := by
    refine ⟨rfl,?_,ht⟩
    rw [← hn]
    exact Nat.mul_le_mul ht (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  obtain ⟨f,hf,hf',hc⟩ := a.measure cost rows (Prod.snd : G → X) d level m L z q hx
    rfl hl hz hs ha _ _ u hsparse lo hi
  refine ⟨m,f,hm,?_,hf,?_,?_⟩
  · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [← hq,Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · have hf'' : (f:ℝ) ≤ 16*(L:ℝ)^2*(2:ℝ)^(gapIndex L+1) := by exact_mod_cast hf'
    exact hf''.trans ((mul_le_mul_of_nonneg_left hub (by positivity)).trans_eq (by unfold L; ring))
  · intro ts ht
    dsimp only
    rw [hn]
    unfold budget
    simp only [Fintype.card_prod (α := I × X) (β := Binary T.size)]
    exact hc ts ht

end QLDPCEncoding.AddressOps.Edge
