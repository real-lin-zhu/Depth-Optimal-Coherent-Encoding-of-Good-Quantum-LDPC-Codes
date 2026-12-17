import QLDPCEncoding.SupportOrder
import QLDPCEncoding.OrderedTranspose

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset EvalTree
variable {I : Type} [Fintype I] [DecidableEq I] {m L B q k : ℕ} {D : ℝ}

omit [Fintype I] in
theorem supported (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k) :
    ∃ (T : Bits E →ₗ[Bit] Bits (Active I k)) (A : CleanAddition T Empty),
      A.layers.length = 1 ∧ A.layers.flatten.length = E.card ∧
      A.layers = supportRows order E he ∧ (eval I k).comp T = TailEvaluation.evaluation E := by
  let e := supportMap E he
  obtain ⟨C,d,g,hc⟩ := copyLeaf (supportOrder order E)
  obtain ⟨A,da,ga,ha⟩ := C.padded e
  refine ⟨_,A,da.trans d,ga.trans (g.trans (Fintype.card_coe E)),?_,?_⟩
  · rw [ha,hc]
    rfl
  apply LinearMap.ext
  intro x
  funext s
  rw [LinearMap.comp_apply,evalFull]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ E
  · rw [fullCoeffs,dif_pos (he t ht)]
    exact (CleanAddition.padTargetAt e x ⟨t,ht⟩).trans (by rw [TailEvaluation.pad,dif_pos ht])
  · rw [TailEvaluation.pad,dif_neg ht,fullCoeffs]
    split
    · rename_i h
      apply CleanAddition.padTargetOff e x ⟨t,h⟩
      rintro ⟨a,ha⟩
      exact ht ((show a.val = t from congrArg Subtype.val ha) ▸ a.property)
    · rfl

theorem fastEvaluation (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k)
    (s : Settings m L B q D) (hs : B*L^3 ≤ m) (ht : B^2*L^2 ≤ m)
    (hi : Fintype.card I = m) (hq : q = 2^m) (hk : D = (m:ℝ)/2-k)
    (hb : D/(16*m)*B ≤ 2) :
    ∃ (V : Index) (A : CleanAddition (TailEvaluation.evaluation E) V.carrier),
      Fintype.card V.carrier ≤ 14*q ∧
      A.layers.flatten.length ≤ 422*B*L^2*q ∧ A.layers.length ≤ 1022*m ∧
      A.layers.length = 2+slicedDepth m L B k ∧
      (∃ w : WireOrder V.carrier, fastLayers order E he L B q = some ⟨⟨V,w⟩,A.layers⟩) ∧
      LayerBlock (emitTerminal m (numericPlan m L B k).terminal).value
        (1+(2*(3*L)+1+L*(B*(12*(10*L+1)+12)))) A.layers := by
  have hl := s.hl
  have hm := s.hm
  have hB := positiveB s
  have hp : 3*L ≤ m := by
    have h : 3 ≤ L^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (L^3) hB,Nat.mul_le_mul_right L h]
  let P := Fin (3*L)
  let U := Fin (m-3*L)
  have hu : Fintype.card U + 3*L = m := by simp [U,Nat.sub_add_cancel hp]
  let e := splitOrder order L hp
  obtain ⟨W,C,w,g,d,iss,de,block⟩ := slicedAdder (cardOrder (Equiv.refl P)) (cardOrder (Equiv.refl U)) k s hs ht (Fintype.card_fin (3*L)) hu hq hk hb
  let i := renameActive e k
  let j := renameSet e
  have h : (LinearEquiv.funCongrLeft Bit Bit j.symm).toLinearMap.comp
      ((eval (P ⊕ U) k).comp (LinearEquiv.funCongrLeft Bit Bit i).toLinearMap) = eval I k := by
    apply LinearMap.ext
    intro x
    funext y
    change eval (P ⊕ U) k (x ∘ i) (j.symm y) = _
    rw [renameEval]
    exact congrArg (eval I k x) (j.apply_symm_apply y)
  have hw : Fintype.card (Finset I) = q := by rw [Fintype.card_finset,hi,hq]
  have hc : Fintype.card (Active I k) ≤ q :=
    (Fintype.card_le_of_injective (fun a : Active I k => a.val) Subtype.val_injective).trans_eq hw
  have hf := (card_le_univ E).trans_eq hw
  obtain ⟨T,A,da,ga,hlay,ha⟩ := supported order E he
  rw [← ha,← h]
  obtain ⟨gc,dc⟩ := C.reindex_resources i j
  obtain ⟨gg,dd⟩ := A.compose_resources (C.reindex i j)
  refine ⟨⟨Active I k ⊕ Empty ⊕ W.index.carrier⟩,A.compose (C.reindex i j),?_,?_,?_,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_empty]; omega
  · rw [gg,ga,gc]
    have h1 : 1 ≤ B*L^2 := by change 0 < B*L^2; positivity
    nlinarith [Nat.mul_le_mul_right q h1]
  · rw [dd,da,dc]; omega
  · refine ⟨by rw [dd,da,dc,de],?_,?_⟩
    · refine ⟨(supportBank order k W).order,?_⟩
      rw [fastLayers,dif_pos hp,iss,← hlay]
      rfl
    have kept := KeepsBlocks.compose A (C.reindex i j)
      (block.embed (i.sumCongr (j.sumCongr (Equiv.refl _))).toEmbedding)
    rw [da] at kept
    exact kept

theorem bothDirections (order : Fin m ≃ I) (E : Finset (Finset I)) (hq : q = 2^Fintype.card I)
    (V : Index) (A : CleanAddition (TailEvaluation.evaluation E) V.carrier)
    (w : Fintype.card V.carrier ≤ 14*q) :
    ∃ C : CleanAddition (transpose (TailEvaluation.evaluation E))
      (BorrowedReadout.Bank (Finset I) E V.carrier),
      Fintype.card (BorrowedReadout.Bank (Finset I) E V.carrier) ≤ 16*q ∧
      C.layers.flatten.length ≤ 4*A.layers.flatten.length + 4*q ∧
      C.layers.length = 4*A.layers.length+4 ∧
      C.layers = BorrowedReadout.transposeRows (supportOrder order E)
        (WireOrder.masks order).toVisitOrder A.layers := by
  obtain ⟨C,g,d,hc⟩ := BorrowedReadout.orderedTranspose (supportOrder order E)
    (WireOrder.masks order).toVisitOrder A
  have hi : Fintype.card (Finset I) = q := Fintype.card_finset.trans hq.symm
  have he : Fintype.card E ≤ q := by rw [Fintype.card_coe]; exact (card_le_univ E).trans_eq hi
  refine ⟨C,?_,?_,d,hc⟩
  · simp only [BorrowedReadout.Bank,AdditionWires,Fintype.card_sum]
    omega
  · omega

end
end QLDPCEncoding.AdditiveFFT
