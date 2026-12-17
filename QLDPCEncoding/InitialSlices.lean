import QLDPCEncoding.TerminalSchedule
import QLDPCEncoding.BlockPlacement

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset
variable {P U : Type} (k : ℕ)

def sliceInput : (Σ b : Active U k, Active P (k-b.val.card)) ≃ Active (P ⊕ U) k where
  toFun t := ⟨t.2.val.disjSum t.1.val, by
    rw [card_disjSum]
    have h := t.1.property
    have g := t.2.property
    omega⟩
  invFun s := by
    have h : s.val.toLeft.card + s.val.toRight.card ≤ k :=
      card_toLeft_add_card_toRight.le.trans s.property
    exact ⟨⟨s.val.toRight,by omega⟩,⟨s.val.toLeft,by dsimp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    have aux (s t : Active U k) (u : Active P (k-s.val.card)) (v : Active P (k-t.val.card))
        (h : s.val = t.val) (g : u.val = v.val) :
        (⟨s,u⟩ : Σ b : Active U k, Active P (k-b.val.card)) = ⟨t,v⟩ := by
      obtain rfl := Subtype.ext h
      rw [show u = v from Subtype.ext g]
    apply aux <;> simp
  right_inv s := Subtype.ext toLeft_disjSum_toRight

def sliceOutput : (Σ _ : Active U k, Finset P) ≃ (Σ _ : Finset P, Active U k) where
  toFun p := ⟨p.2,p.1⟩
  invFun p := ⟨p.2,p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sliceMap (P U : Type) (k : ℕ) :
    Bits (Active (P ⊕ U) k) →ₗ[Bit] Bits (Σ _ : Finset P, Active U k) :=
  (LinearEquiv.funCongrLeft Bit Bit (sliceOutput k).symm).toLinearMap.comp
    ((CleanAddition.blockMap (fun b : Active U k => eval P (k-b.val.card))).comp
      (LinearEquiv.funCongrLeft Bit Bit (sliceInput k)).toLinearMap)

theorem sliceCorrect (x : Bits (Active (P ⊕ U) k)) (a : Finset P) (s : Finset U) :
    eval U k (fun b => sliceMap P U k x ⟨a,b⟩) s = eval (P ⊕ U) k x (a.disjSum s) := by
  rw [evalFull,evalFull,TailEvaluation.sliced]
  apply sum_congr rfl
  intro b _
  by_cases hb : b.card ≤ k
  · rw [fullCoeffs,dif_pos hb]
    change eval P (k-b.card) (fun t => x (sliceInput k ⟨⟨b,hb⟩,t⟩)) a =
      ∑ c ∈ a.powerset, fullCoeffs k x (c.disjSum b)
    rw [evalFull]
    apply sum_congr rfl
    intro c _
    by_cases hc : c.card ≤ k-b.card
    · rw [fullCoeffs,dif_pos hc,fullCoeffs,dif_pos (by rw [card_disjSum]; omega)]
      rfl
    · rw [fullCoeffs,dif_neg hc,fullCoeffs,dif_neg (by rw [card_disjSum]; omega)]
  · rw [fullCoeffs,dif_neg hb]
    symm
    exact TailEvaluation.slicedCap _ _ _ k (fun S h => by rw [fullCoeffs,dif_neg (by omega)])
      (by omega)

variable [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]

def initialRows (_prefixOrder : Fin (Fintype.card P) ≃ P)
    (order : Fin (Fintype.card U) ≃ U)
    (rows : ∀ b : Active U k, List (List (CNOT (AdditionWires
      (Active P (k-b.val.card)) (Finset P) Empty)))) :=
  let ls := (List.range (2*Fintype.card P + 1)).map fun n =>
    (Suffix.activeMasks order k).flatMap fun b =>
      (if h : n < (rows b).length then (rows b)[n] else []).map
        (CNOT.embed (TableProgram.slot b))
  let e := CleanAddition.tableLayout (X := fun b : Active U k => Active P (k-b.val.card))
    (Y := fun _ => Finset P) (V := fun _ => Empty)
  let f := (sliceInput (P := P) (U := U) k).sumCongr
    ((sliceOutput k).sumCongr (Equiv.refl (Σ _ : Active U k, Empty)))
  CNOT.embedLayers f.toEmbedding (CNOT.embedLayers e.toEmbedding ls)

def sliceLayers (prefixOrder : Fin (Fintype.card P) ≃ P)
    (order : Fin (Fintype.card U) ≃ U) :=
  initialRows k prefixOrder order fun b =>
    (terminalPass ⟨⟨P⟩,k-b.val.card,prefixOrder⟩).layers

/-- All initial substitutions run in parallel on disjoint suffix fibers. -/
theorem sliceCircuit (prefixOrder : Fin (Fintype.card P) ≃ P)
    (order : Fin (Fintype.card U) ≃ U) :
    ∃ A : CleanAddition (sliceMap P U k) (Σ _ : Active U k, Empty),
      A.layers.length = 2*Fintype.card P + 1 ∧
      A.layers.flatten.length ≤
        (2*Fintype.card P+1)*2^Fintype.card P * Fintype.card (Active U k) ∧
      A.layers = sliceLayers k prefixOrder order := by
  choose A hd hg he using fun b : Active U k => directOn (k-b.val.card) prefixOrder
  obtain ⟨hn,ha,_⟩ := Suffix.activeMasks_spec order k
  obtain ⟨B,hb,d,g⟩ := CleanAddition.orderedTables _ hn ha A _ (fun b => (hd b).le)
  obtain ⟨g',d'⟩ := B.reindex_resources (sliceInput k) (sliceOutput k)
  refine ⟨B.reindex (sliceInput k) (sliceOutput k),d'.trans d,?_,?_⟩
  case refine_2 =>
    have hl (b : Active U k) : (A b).layers =
        (terminalPass ⟨⟨P⟩,k-b.val.card,prefixOrder⟩).layers := he b
    unfold sliceLayers
    rw [← funext hl]
    change CNOT.embedLayers _ B.layers = _
    rw [hb]
    rfl
  rw [g',g]
  calc
    _ ≤ ∑ _ : Active U k, (2*Fintype.card P+1)*2^Fintype.card P := by
      apply sum_le_sum
      intro b _
      apply (hg b).trans
      rw [add_mul,one_mul,mul_assoc]
      apply Nat.add_le_add_left
      exact (Fintype.card_le_of_injective (fun a : Active P (k-b.val.card) => a.val)
        Subtype.val_injective).trans_eq Fintype.card_finset
    _ = _ := by simp [Nat.mul_comm]

def joinOutputs : (Σ _ : Finset P, Finset U) ≃ Finset (P ⊕ U) where
  toFun p := p.1.disjSum p.2
  invFun s := ⟨s.toLeft,s.toRight⟩
  left_inv p := by simp
  right_inv _ := toLeft_disjSum_toRight

abbrev SliceWork (P U : Type) (k : ℕ) (W : Type) :=
  (Σ _ : Finset P, Active U k) ⊕ ((Σ _ : Active U k, Empty) ⊕ W)

def joinSliceLayers (prefixOrder : Fin (Fintype.card P) ≃ P)
    (order : Fin (Fintype.card U) ≃ U) {W : Type}
    (ls : List (List (CNOT (AdditionWires (Σ _ : Finset P, Active U k)
      (Σ _ : Finset P, Finset U) W)))) :=
  let e := (Equiv.refl (Active (P ⊕ U) k)).sumCongr
    ((joinOutputs (P := P) (U := U)).sumCongr (Equiv.refl (SliceWork P U k W)))
  CNOT.embedLayers e.toEmbedding (CleanAddition.composeLayers (sliceLayers k prefixOrder order) ls)

/-- Compose with any joint evaluator of the sliced tasks. The substitution
is run a second time to erase all the sliced coefficients. -/
theorem joinSlices (prefixOrder : Fin (Fintype.card P) ≃ P)
    (order : Fin (Fintype.card U) ≃ U) {W : Type} [DecidableEq W]
    (B : CleanAddition (CleanAddition.blockMap (fun _ : Finset P => eval U k)) W) :
    ∃ A : CleanAddition (eval (P ⊕ U) k) (SliceWork P U k W),
      A.layers.length = 2*(2*Fintype.card P + 1) + B.layers.length ∧
      A.layers.flatten.length ≤
        2*((2*Fintype.card P+1)*2^Fintype.card P * Fintype.card (Active U k)) +
        B.layers.flatten.length ∧
      KeepsBlocks B.layers A.layers (2*Fintype.card P+1) ∧
      A.layers = joinSliceLayers k prefixOrder order B.layers := by
  obtain ⟨A,da,ga,ha⟩ := sliceCircuit k prefixOrder order
  let i := Equiv.refl (Active (P ⊕ U) k)
  let j := joinOutputs (P := P) (U := U)
  have he : (LinearEquiv.funCongrLeft Bit Bit j.symm).toLinearMap.comp
      (((CleanAddition.blockMap (fun _ : Finset P => eval U k)).comp (sliceMap P U k)).comp
        (LinearEquiv.funCongrLeft Bit Bit i).toLinearMap) = eval (P ⊕ U) k := by
    apply LinearMap.ext
    intro x
    funext s
    obtain ⟨⟨a,b⟩,rfl⟩ := j.surjective s
    change CleanAddition.blockMap (fun _ : Finset P => eval U k) (sliceMap P U k x)
      (j.symm (j ⟨a,b⟩)) = _
    rw [j.symm_apply_apply]
    exact sliceCorrect k x a b
  rw [← he]
  obtain ⟨g,d⟩ := (A.compose B).reindex_resources i j
  obtain ⟨gc,dc⟩ := A.compose_resources B
  refine ⟨(A.compose B).reindex i j,?_,?_,?_,?_⟩
  · rw [d,dc,da]
  · rw [g,gc]; omega
  · intro X rs n h
    rw [← da]
    exact (KeepsBlocks.compose A B h).embed
      (i.sumCongr (j.sumCongr (Equiv.refl _))).toEmbedding

  · unfold joinSliceLayers
    rw [← ha]
    rfl

omit [DecidableEq P] [DecidableEq U] in
theorem sliceStorage (W : Type) [Fintype W] :
    Fintype.card (SliceWork P U k W) =
    2^Fintype.card P * Fintype.card (Active U k) + Fintype.card W := by
  simp [SliceWork,Fintype.card_sigma]

end
end QLDPCEncoding.AdditiveFFT
