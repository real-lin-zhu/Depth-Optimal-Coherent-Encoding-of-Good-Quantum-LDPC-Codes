import QLDPCEncoding.TerminalOutput
import QLDPCEncoding.DenseOutput

namespace QLDPCEncoding.AdditiveFFT
open BitListing

/-- Assign consecutive addresses to the distinct keys occurring in the
emitted layers. The wire count fixes the width of the serialized addresses. -/
def denseTerminal {n : ℕ} (hn : 0 < n) (m : ℕ) (xs : List TaskCode) :
    Counted (Option (List Bool)) := do
  let rows ← emitTerminal m xs
  let ks ← numberKeys (terminalWidth m) (keysOf terminalKey rows)
  let out ← outputRows (terminalWidth m) terminalKey (denseTable hn ks) rows
  (⟨out,rows.flatten.length * (100*(m+2)^2) +
    (ks.length+2*rows.flatten.length)*(6*terminalWidth m+6)⟩ : Counted _)

def denseFactor (m : ℕ) := terminalFactor m +
  (1+2*(2*m+1)*((5*(2*m+5)+7)*(terminalWidth m+1)) +
    (16+2*(2*m+1))*(6*terminalWidth m+6))

theorem numberingCost {m n g a : ℕ} (hn : n ≤ 16*2^m) (ha : a ≤ n)
    (hg : g ≤ (2*m+1)*2^m) :
    2^m * terminalFactor m + (1+2*g*((5*Nat.clog 2 (2*g)+7)*(terminalWidth m+1)) +
      (a+2*g)*(6*terminalWidth m+6)) ≤ 2^m*denseFactor m := by
  have hs : 2*g ≤ 2*(2*m+1)*2^m := by rw [mul_assoc]; omega
  have hc : Nat.clog 2 (2*g) ≤ 2*m+5 := by
    apply Nat.clog_le_of_le_pow
    rw [show 2*m+5 = (m+5)+m by omega,pow_add,pow_add]
    have h := Nat.lt_two_pow_self (n := m)
    exact hs.trans (Nat.mul_le_mul_right _ (by norm_num; omega))
  have hw := ha.trans hn
  have hq : 1 ≤ 2^m := Nat.one_le_two_pow
  refine le_trans (b := 2^m * terminalFactor m +
    (2^m + 2*(2*m+1)*2^m*((5*(2*m+5)+7)*(terminalWidth m+1)) +
      (16*2^m+2*(2*m+1)*2^m)*(6*terminalWidth m+6))) ?_ ?_
  · gcongr
  · unfold denseFactor
    exact le_of_eq (by ring)

theorem denseTerminal_spec {m L k n : ℕ} {W : Type} (hm : 1 ≤ m) (hl : 64 ≤ L)
    (hL : L = Nat.clog 2 (m+2)) (hD : 128*Real.sqrt m*L ≤ (m:ℝ)/2-k)
    (hn : 0 < n) (hw : n ≤ 16*2^m) [Fintype W] (size : Fintype.card W = n)
    {ls : List (List (CNOT W))}
    (block : LayerBlock (emitTerminal m (numericPlan m L (intervalRounds m k) k).terminal).value
      (terminalOffset m L k) ls) :
    ∃ e : W ≃ Fin n,
      let z := denseTerminal hn m (numericPlan m L (intervalRounds m k) k).terminal
      z.value = some (layered (gate (Equiv.refl _))
        (((CNOT.embedLayers e.toEmbedding ls).drop (terminalOffset m L k)).take (2*m+1))).value ∧
      z.work ≤ 2^m*denseFactor m := by
  obtain ⟨s,hs,_,hb⟩ := integerParameters hm hl hL hD
  obtain ⟨_,hg,hu⟩ := numericTerminal s hs (k := k) rfl hb
  let xs := (numericPlan m L (intervalRounds m k) k).terminal
  let rows := (emitTerminal m xs).value
  let ks := numberKeys (terminalWidth m) (keysOf terminalKey rows)
  obtain ⟨unique,all,cost⟩ := numberKeys_spec (terminalWidth m) (keysOf terminalKey rows)
  obtain ⟨ha,e,eq,b⟩ := denseOutput hn terminalKey (terminalWidth m) block
    (Fintype.equivFinOfCardEq size) ks.value unique all
  have len : (emitTerminal m xs).value.length = 2*m+1 := by
    simp [emitTerminal,terminalSchedule]
  rw [len] at eq b
  rw [keysOf_length] at cost
  refine ⟨e,eq,?_⟩
  simp only [denseTerminal,Counted.bind_work,Counted.bind_value]
  have h := terminalCost hw ha hg hu
  apply le_trans _ (numberingCost hw ha hg)
  dsimp only [ks,rows,xs] at *
  omega

end QLDPCEncoding.AdditiveFFT
