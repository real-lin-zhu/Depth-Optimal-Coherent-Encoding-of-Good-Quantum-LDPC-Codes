import QLDPCEncoding.FrontierProgram
import QLDPCEncoding.EvaluationTerminal

namespace QLDPCEncoding.AdditiveFFT
open BitListing EvalTree

def planTerminal (m k : ℕ) : Counted (List TaskCode) := do
  let L := Nat.clog 2 (m+2)
  let B := intervalRounds m k
  let roots := List.replicate (2^(3*L)) (TaskCode.mk (m-3*L) k false)
  let start ← (⟨roots,32*(m+1)+4*2^(3*L)⟩ : Counted _)
  visitPlan m L B L start

def descriptorFactor (m : ℕ) := 32*(m+1)+4+(m+1)+(2*m+1)*visitUnit m

theorem planTerminal_spec {m k : ℕ} (hm : 1 ≤ m) (hl : 64 ≤ Nat.clog 2 (m+2))
    (hD : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k) :
    let L := Nat.clog 2 (m+2)
    (planTerminal m k).value = (numericPlan m L (intervalRounds m k) k).terminal ∧
    (planTerminal m k).work ≤ 2^m * descriptorFactor m := by
  intro L
  let B := intervalRounds m k
  obtain ⟨s,hs,_,hb⟩ := integerParameters hm hl rfl hD
  obtain ⟨o,t,hr,hvol,he⟩ := numericRoots s hs (k := k) rfl hb
  have h := countPlan_le s L o t hr
  rw [hvol,he] at h
  obtain ⟨a,b⟩ := visitPlan_spec m L B k (2^m) L
    (List.replicate (2^(3*L)) ⟨m-3*L,k,false⟩)
  refine ⟨a,?_⟩
  have hB : B ≤ m := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^3)).trans hs
  have hL : L ≤ m := s.hL
  have hp : 3*L ≤ m := by
    have ht : 3 ≤ L^2 := by change 64 ≤ L at hl; nlinarith
    have ho : 1 ≤ B := positiveB s
    change B*L^3 ≤ m at hs
    nlinarith [Nat.mul_le_mul_right (L^3) ho,Nat.mul_le_mul_right L ht]
  have hrp : (2:ℕ)^(3*L) ≤ 2^m := Nat.pow_le_pow_right (by decide) hp
  have hq : 1 ≤ 2^m := Nat.one_le_two_pow
  have huv : visitUnit L ≤ visitUnit m := by unfold visitUnit nodeBase; gcongr
  have ht := b.trans (Nat.add_le_add_left (Nat.mul_le_mul h huv) _)
  have hc : 32*(m+1) ≤ 32*(m+1)*2^m := Nat.le_mul_of_pos_right _ hq
  have hd : L+1 ≤ (m+1)*2^m := (Nat.succ_le_succ hL).trans (Nat.le_mul_of_pos_right _ hq)
  simp only [planTerminal,Counted.bind_work,Counted.bind_value]
  apply (Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left 4 hrp)) ht).trans
  change _ + (L+1 + (2*B+1)*2^m*visitUnit m) ≤ _
  apply (Nat.add_le_add_left (Nat.add_le_add hd
    (Nat.mul_le_mul_right (visitUnit m) (Nat.mul_le_mul_right (2^m)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) 1)))) _).trans
  unfold descriptorFactor
  exact le_of_eq (by ring)

def programTerminal (m k : ℕ) : Counted (Option (List Bool)) := do
  let xs ← planTerminal m k
  denseTerminal (n := 16*2^m) (by positivity) m xs

theorem programTerminal_spec {m k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k)
    (hi : Fintype.card I = m) (hm : 1 ≤ m) (hl : 64 ≤ Nat.clog 2 (m+2))
    (hD : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k) :
    let L := Nat.clog 2 (m+2)
    ∃ (V : Index) (A : CleanAddition (TailEvaluation.evaluation E) V.carrier)
      (e : AdditionWires E (Finset I) V.carrier ↪ Fin (16*2^m)),
      Fintype.card V.carrier ≤ 14*2^m ∧
      (A.layers.flatten.length : ℝ) ≤ 2^66 * evaluationScale m L ((m:ℝ)/2-k) ∧
      A.layers.length ≤ 1022*m ∧ A.layers.length = evaluationDepth m k ∧
      (programTerminal m k).value = some (layered (gate (Equiv.refl _))
        (((CNOT.embedLayers e A.layers).drop (terminalOffset m L k)).take (2*m+1))).value ∧
      (programTerminal m k).work ≤ 2^m*(descriptorFactor m + denseFactor m) := by
  obtain ⟨V,A,e,w,g,d,de,v,b⟩ := evaluationTerminal_spec E he hi hm hl hD
  obtain ⟨a,c⟩ := planTerminal_spec hm hl hD
  simp only [programTerminal,Counted.bind_value,Counted.bind_work,a,mul_add]
  exact ⟨V,A,e,w,g,d,de,v,Nat.add_le_add c b⟩

end QLDPCEncoding.AdditiveFFT
