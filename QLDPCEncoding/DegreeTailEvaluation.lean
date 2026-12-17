import QLDPCEncoding.IntervalCount
import QLDPCEncoding.SmallLayers

namespace QLDPCEncoding.AdditiveFFT
def evaluationDepth (m k : ℕ) :=
  let L := Nat.clog 2 (m+2)
  if 64 ≤ L then 2+slicedDepth m L (intervalRounds m k) k else 2*m+1

def forwardLayers {m k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k) :
    Option (EvalTree.AdderImage E (Finset I)) :=
  let L := Nat.clog 2 (m+2)
  if 64 ≤ L then fastLayers order E he L (intervalRounds m k) (2^m)
  else some ⟨Bank.empty,smallLayers order E⟩

structure EvaluationLayers {I : Type} (E : Finset (Finset I)) where
  workspace : Bank
  forward : List (List (CNOT (AdditionWires E (Finset I) workspace.index.carrier)))
  backward : List (List (CNOT (BorrowedReadout.Wire (Finset I) E workspace.index.carrier)))

def evaluationLayers {m k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k) :
    Option (EvaluationLayers E) :=
  (forwardLayers order E he).map fun p =>
    ⟨p.1,p.2,BorrowedReadout.transposeRows (supportOrder order E)
      (WireOrder.masks order).toVisitOrder p.2⟩

noncomputable section
open Finset

def evaluationScale (m L : ℕ) (D : ℝ) := (2:ℝ)^m * m * L^2 / D

variable {m L k : ℕ} {D : ℝ} {I : Type} [Fintype I] [DecidableEq I]

theorem scaleLower (hl : 1 ≤ L) (hd : 0 < D) (hk : D = (m:ℝ)/2-k) :
    (2:ℝ)^m ≤ evaluationScale m L D := by
  unfold evaluationScale
  apply (le_div_iff₀ hd).mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (1:ℝ) ≤ L := by exact_mod_cast hl
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 2)) (Nat.cast_nonneg m)]

theorem scaleUpper (hm : 1 ≤ m) (hd : 0 < D) (B : ℕ)
    (hb : D/(16*m)*B ≤ 2) :
    ((422*B*L^2*2^m : ℕ):ℝ) ≤ 13504*evaluationScale m L D := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 16*m)] at hb
  unfold evaluationScale
  rw [← mul_div_assoc,le_div_iff₀ hd]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hb
    (by positivity : (0:ℝ) ≤ 422*(L:ℝ)^2*2^m)]

theorem evaluationForward (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k)
    (hi : Fintype.card I = m) (hm : 1 ≤ m) (hL : L = Nat.clog 2 (m+2))
    (hk : D = (m:ℝ)/2-k) (hD : 128*Real.sqrt m*L ≤ D) :
    ∃ (V : Index) (A : CleanAddition (TailEvaluation.evaluation E) V.carrier),
      Fintype.card V.carrier ≤ 14*2^m ∧
      (A.layers.flatten.length : ℝ) ≤ 2^66 * evaluationScale m L D ∧
      A.layers.length ≤ 1022*m ∧ A.layers.length = evaluationDepth m k ∧
      (∃ o : WireOrder V.carrier, forwardLayers order E he = some ⟨⟨V,o⟩,A.layers⟩) ∧
      (64 ≤ L → LayerBlock (emitTerminal m (numericPlan m L (intervalRounds m k) k).terminal).value
        (1+(2*(3*L)+1+L*(intervalRounds m k*(12*(10*L+1)+12)))) A.layers) := by
  obtain ⟨hp,hl,_⟩ := logFacts hL
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hx := scaleLower hl hd hk
  by_cases h : 64 ≤ L
  · have hp' := integerParameters (k := k) hm h hL (by rwa [← hk])
    dsimp only at hp'
    rw [← hk] at hp'
    obtain ⟨s,hs,ht,hb⟩ := hp'
    obtain ⟨V,A,w,g,d,de,issued,block⟩ := fastEvaluation order E he s hs ht hi rfl hk hb
    refine ⟨V,A,w,(Nat.cast_le.mpr g).trans ((scaleUpper hm hd _ hb).trans ?_),d,by simpa only [evaluationDepth,← hL,h,if_true] using de,by simpa only [forwardLayers,← hL,h,if_true] using issued,fun _ => block⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) hx)
  · obtain ⟨A,d,g,hsmall⟩ := smallLayers_spec order E
    have hw : E.card ≤ 2^m := by simpa [hi] using card_le_univ E
    have hh : m+2 ≤ 2^64 := hp.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have ha : A.layers.flatten.length ≤ 2^66 * 2^m := by
      nlinarith [Nat.mul_le_mul_right (2^m) hh]
    refine ⟨⟨Empty⟩,A,by simp,?_,by omega,by simpa only [evaluationDepth,← hL,if_neg h] using d,⟨WireOrder.empty,by simp only [forwardLayers,← hL,if_neg h,hsmall]; rfl⟩,fun hl => (h hl).elim⟩
    exact le_trans (by exact_mod_cast ha : (A.layers.flatten.length : ℝ) ≤ 2^66 * (2:ℝ)^m)
      (mul_le_mul_of_nonneg_left hx (by positivity))

/-- Lemma 7, equation (5.14), including arbitrary subsets of the degree
tail. Listing complexity is separate from physical circuit resources. -/
theorem evaluationBoth (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k)
    (hi : Fintype.card I = m) (hm : 1 ≤ m) (hL : L = Nat.clog 2 (m+2))
    (hk : D = (m:ℝ)/2-k) (hD : 128*Real.sqrt m*L ≤ D) :
    ∃ (V : Index) (A : CleanAddition (TailEvaluation.evaluation E) V.carrier)
      (C : CleanAddition (transpose (TailEvaluation.evaluation E))
        (BorrowedReadout.Bank (Finset I) E V.carrier)),
      Fintype.card V.carrier ≤ 14*2^m ∧ Fintype.card (BorrowedReadout.Bank (Finset I) E V.carrier) ≤ 16*2^m ∧
      (A.layers.flatten.length : ℝ) ≤ 2^66 * evaluationScale m L D ∧
      (C.layers.flatten.length : ℝ) ≤ 2^69 * evaluationScale m L D ∧
      A.layers.length ≤ 1022*m ∧ C.layers.length ≤ 4092*m ∧
      A.layers.length = evaluationDepth m k ∧ C.layers.length = 4*evaluationDepth m k+4 ∧
      (∃ o : WireOrder V.carrier, evaluationLayers order E he = some ⟨⟨V,o⟩,A.layers,C.layers⟩) ∧
      (64 ≤ L → LayerBlock (emitTerminal m (numericPlan m L (intervalRounds m k) k).terminal).value
        (1+(2*(3*L)+1+L*(intervalRounds m k*(12*(10*L+1)+12)))) A.layers) := by
  obtain ⟨V,A,w,g,d,de,⟨o,iss⟩,block⟩ := evaluationForward order E he hi hm hL hk hD
  obtain ⟨C,wc,gc,dc,hl⟩ := bothDirections order E (q := 2^m) (by rw [hi]) V A w
  refine ⟨V,A,C,w,wc,g,?_,d,by omega,de,by rw [dc,de],⟨o,by rw [evaluationLayers,iss,hl]; rfl⟩,block⟩
  have hl := (logFacts hL).2.1
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hx := scaleLower hl hd hk
  apply (Nat.cast_le.mpr gc).trans
  push_cast
  linarith [show (0:ℝ) ≤ 2^m by positivity]

end
end QLDPCEncoding.AdditiveFFT
