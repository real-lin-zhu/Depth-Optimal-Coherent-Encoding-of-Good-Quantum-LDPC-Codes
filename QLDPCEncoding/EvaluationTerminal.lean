import QLDPCEncoding.DenseTerminal

namespace QLDPCEncoding.AdditiveFFT
open BitListing

/-- The address width depends only on the evaluation dimension. The
charge below starts with the terminal descriptor list already computed. -/
def evaluationTerminal (m k : ℕ) :=
  let L := Nat.clog 2 (m+2)
  denseTerminal (n := 16*2^m) (by positivity) m
    (numericPlan m L (intervalRounds m k) k).terminal

/-- The same forward adder attaining Lemma 7 admits this numbering.
An embedding labels its existing wires, without allocating a padded circuit. -/
theorem evaluationTerminal_spec {m k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k)
    (hi : Fintype.card I = m) (hm : 1 ≤ m) (hl : 64 ≤ Nat.clog 2 (m+2))
    (hD : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k) :
    let L := Nat.clog 2 (m+2)
    ∃ (V : Index) (A : CleanAddition (TailEvaluation.evaluation E) V.carrier)
      (e : AdditionWires E (Finset I) V.carrier ↪ Fin (16*2^m)),
      Fintype.card V.carrier ≤ 14*2^m ∧
      (A.layers.flatten.length : ℝ) ≤ 2^66 * evaluationScale m L ((m:ℝ)/2-k) ∧
      A.layers.length ≤ 1022*m ∧ A.layers.length = evaluationDepth m k ∧
      (evaluationTerminal m k).value = some (layered (gate (Equiv.refl _))
        (((CNOT.embedLayers e A.layers).drop (terminalOffset m L k)).take (2*m+1))).value ∧
      (evaluationTerminal m k).work ≤ 2^m*denseFactor m := by
  intro L
  obtain ⟨V,A,w,g,d,de,_,block⟩ := evaluationForward (Fintype.equivFinOfCardEq hi).symm E he hi hm rfl rfl hD
  have hc : Fintype.card (AdditionWires E (Finset I) V.carrier) ≤
      Fintype.card (Fin (16*2^m)) := by
    have h := Finset.card_le_univ E
    simp only [AdditionWires,Fintype.card_sum,Fintype.card_finset,Fintype.card_coe,
      Fintype.card_fin,hi] at h ⊢
    omega
  obtain ⟨addr⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨p,hv,hw⟩ := denseTerminal_spec hm hl rfl hD (by positivity) le_rfl
    (Fintype.card_fin _) ((block hl).embed addr)
  refine ⟨V,A,addr.trans p.toEmbedding,w,g,d,de,?_,hw⟩
  have eq : CNOT.embedLayers p.toEmbedding (CNOT.embedLayers addr A.layers) =
      CNOT.embedLayers (addr.trans p.toEmbedding) A.layers := by
    simp only [CNOT.embedLayers,List.map_map,Function.comp_def]
    rfl
  rw [eq] at hv
  exact hv

end QLDPCEncoding.AdditiveFFT
