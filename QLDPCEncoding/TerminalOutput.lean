import QLDPCEncoding.TerminalBudget
import QLDPCEncoding.BlockOutput

namespace QLDPCEncoding.AdditiveFFT
open BitListing

def terminalWidth (m : ℕ) := 4*(m+3)

/-- Lookup and serialization from the terminal descriptors and a wire table.
Include two mask conversions and pair calculations per gate. -/
def writeTerminal {n : ℕ} (m : ℕ) (xs : List TaskCode) (table : List (Fin n × ℕ)) :
    Counted (Option (List Bool)) := do
  let rows ← emitTerminal m xs
  let ans ← outputRows (terminalWidth m) terminalKey table rows
  (⟨ans,rows.flatten.length * (100*(m+2)^2)⟩ : Counted _)

def terminalFactor (m : ℕ) :=
  2*m+2+32*(m+2)^3 +
  (2*((2*m+17)*((10*(2*m+5)+10)*(terminalWidth m+1))) +
    (2*m+1+(2*m+1))*(10*terminalWidth m+10) +
    26*(1+2*(2*m+1)+(2*m+1)*(1+2*(m+4))) + (2*m+1)*(100*(m+2)^2))

theorem terminalCost {m n g a u : ℕ} (hn : n ≤ 16*2^m) (ha : a ≤ n)
    (hg : g ≤ (2*m+1)*2^m) (hu : u ≤ 2*m+2+2^m*(32*(m+2)^3)) :
    u + (outputBudget (terminalWidth m) n g (2*m+1) a + g*(100*(m+2)^2)) ≤
      2^m * terminalFactor m := by
  have hq : 1 ≤ 2^m := Nat.one_le_two_pow
  have hw : Nat.clog 2 n ≤ m+4 := Nat.clog_le_of_le_pow (hn.trans_eq (by
    rw [pow_add,mul_comm]; rfl))
  have hs : g+a ≤ (2*m+17)*2^m := by nlinarith
  have hc : Nat.clog 2 (g+a) ≤ 2*m+5 := by
    apply Nat.clog_le_of_le_pow
    rw [show 2*m+5 = (m+5)+m by omega,pow_add,pow_add]
    have h := Nat.lt_two_pow_self (n := m)
    exact hs.trans (Nat.mul_le_mul_right _ (by norm_num; omega))
  have hd : 2*m+1 ≤ (2*m+1)*2^m := Nat.le_mul_of_pos_right _ hq
  have he : 2*m+2 ≤ (2*m+2)*2^m := Nat.le_mul_of_pos_right _ hq
  unfold outputBudget resolveBudget fetchBudget
  apply (Nat.add_le_add hu (Nat.le_refl _)).trans
  apply (Nat.add_le_add (Nat.add_le_add_right he _) (Nat.le_refl _)).trans
  refine le_trans (b := (2*m+2)*2^m + 2^m*(32*(m+2)^3) +
    (2*((2*m+17)*2^m*((10*(2*m+5)+10)*(terminalWidth m+1))) +
    ((2*m+1)*2^m+(2*m+1)*2^m)*(10*terminalWidth m+10) +
    26*(2^m+2*((2*m+1)*2^m)+(2*m+1)*2^m*(1+2*(m+4))) +
    (2*m+1)*2^m*(100*(m+2)^2))) ?_ ?_
  · gcongr
  · unfold terminalFactor
    exact le_of_eq (by ring)

/-- For any physical placement of the evaluation circuit, the terminal
writer reproduces its exact binary slice. The wire table is still an input. -/
theorem writeTerminal_spec {m L k n : ℕ} (hm : 1 ≤ m) (hl : 64 ≤ L)
    (hL : L = Nat.clog 2 (m+2)) (hD : 128*Real.sqrt m*L ≤ (m:ℝ)/2-k)
    (hn : 0 < n) (hw : n ≤ 16*2^m)
    {ls : List (List (CNOT (Fin n)))}
    (block : LayerBlock (emitTerminal m (numericPlan m L (intervalRounds m k) k).terminal).value
      (terminalOffset m L k) ls) :
    ∃ table : List (Fin n × ℕ), table.length ≤ n ∧ (∀ r ∈ table, r.2 < 2^(2*(m+1))) ∧
      ∀ sources, List.Perm sources table →
        let z := writeTerminal m (numericPlan m L (intervalRounds m k) k).terminal sources
        z.value = some (layered (gate (Equiv.refl _))
          ((ls.drop (terminalOffset m L k)).take (2*m+1))).value ∧
        z.work ≤ 2^m * terminalFactor m := by
  obtain ⟨s,hs,_,hb⟩ := integerParameters hm hl hL hD
  obtain ⟨keys,hg,hu⟩ := numericTerminal s hs (k := k) rfl hb
  obtain ⟨table,ht,hlt,get⟩ := outputBlock hn terminalKey block keys
  refine ⟨table,ht,hlt,?_⟩
  intro sources hp
  obtain ⟨eq,cost⟩ := get (terminalWidth m) sources hp
  have len (xs : List TaskCode) : (emitTerminal m xs).value.length = 2*m+1 := by
    simp [emitTerminal,terminalSchedule]
  rw [len] at eq cost
  refine ⟨eq,?_⟩
  simp only [writeTerminal,Counted.bind_work,Counted.bind_value]
  exact (Nat.add_le_add_left (Nat.add_le_add_right cost _) _).trans
    (terminalCost hw (hp.length_eq.trans_le ht) hg hu)

end QLDPCEncoding.AdditiveFFT
