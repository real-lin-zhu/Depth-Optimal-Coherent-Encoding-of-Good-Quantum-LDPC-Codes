import QLDPCEncoding.InitialSlices
import QLDPCEncoding.TerminalWork
import QLDPCEncoding.BatchMaterialization

namespace QLDPCEncoding.AdditiveFFT.InitialEmission
open TableProgram

variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)

def fiber (r : ℕ) : Counted (TableProgram (AdditionWires (Active P r) (Finset P) Empty)) :=
  let d := Fintype.card P
  let z := generateLeaf d r
  let e := ((Equiv.refl (Active (Fin d) r)).sumCongr
    (Equiv.sumEmpty (Finset (Fin d)) Empty).symm).toEmbedding
  let ls := CNOT.embedLayers (leafRename r po) (CNOT.embedLayers e z.value)
  have hv : CNOT.ValidLayers ls := by
    obtain ⟨a,_,_,ha⟩ := directOn r po
    unfold ls z
    rw [(generateLeaf_spec _ _).1]
    have h := a.valid
    rw [ha] at h
    exact h
  ⟨⟨ls,hv⟩,z.work+2*(ls.length+ls.flatten.length)⟩

theorem fiber_eq (r : ℕ) : (fiber po r).value.layers =
    (terminalPass ⟨⟨P⟩,r,po⟩).layers := by
  simp only [fiber,(generateLeaf_spec _ _).1]
  rfl

theorem fiber_spec (r : ℕ) :
    (fiber po r).value.depth = 2*Fintype.card P+1 ∧
    (fiber po r).value.gates ≤ (2*Fintype.card P+1)*2^Fintype.card P ∧
    (fiber po r).work ≤ 2^Fintype.card P*(20*(Fintype.card P+2)^2) := by
  obtain ⟨a,hd,hg,ha⟩ := directOn r po
  have he : (fiber po r).value.layers = a.layers := by rw [fiber_eq,ha]; rfl
  have h : Fintype.card (Active P r) ≤ 2^Fintype.card P :=
    (Fintype.card_le_of_injective (fun a : Active P r => a.val)
      Subtype.val_injective).trans_eq Fintype.card_finset
  refine ⟨by rw [depth,he,hd],?_,?_⟩
  · rw [gates,he,add_mul,one_mul,mul_assoc]
    exact hg.trans (Nat.add_le_add_left h _)
  · change (generateLeaf (Fintype.card P) r).work + 2*((fiber po r).value.layers.length+
      (fiber po r).value.layers.flatten.length) ≤ _
    rw [he,hd]
    apply (Nat.add_le_add (generateLeaf_spec _ _).2 (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (hg.trans (Nat.add_le_add_left h _)) _))).trans
    have hp : 1 ≤ 2^Fintype.card P := Nat.one_le_two_pow
    nlinarith [Nat.mul_le_mul_left (Fintype.card P) hp]

def emit (k : ℕ) :=
  let bs := Suffix.scanActive vo k
  let z := materialize (fun b : Active U k => fiber po (k-b.val.card)) bs.value (2*Fintype.card P+1)
  let e := CleanAddition.tableLayout (X := fun b : Active U k => Active P (k-b.val.card))
    (Y := fun _ => Finset P) (V := fun _ => Empty)
  let f := (sliceInput (P := P) (U := U) k).sumCongr
    ((sliceOutput k).sumCongr (Equiv.refl (Σ _ : Active U k, Empty)))
  let ls := CNOT.embedLayers f.toEmbedding (CNOT.embedLayers e.toEmbedding z.value)
  (⟨ls,bs.work + z.work + 2*(ls.length+ls.flatten.length)⟩ : Counted _)

theorem emit_eq (k : ℕ) : (emit po vo k).value = sliceLayers k po vo := by
  simp only [emit,Suffix.scanActive_eq,materialize_eq _ _ (Suffix.activeMasks_spec vo k).1,
    inOrder]
  unfold TableProgram.merge
  simp only [layerAt,fiber_eq]
  rfl

end QLDPCEncoding.AdditiveFFT.InitialEmission
