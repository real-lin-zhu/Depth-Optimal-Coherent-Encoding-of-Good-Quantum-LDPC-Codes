import QLDPCEncoding.TerminalWork
import QLDPCEncoding.NodeSchedule

namespace QLDPCEncoding.AdditiveFFT

abbrev LocalName := Bool × Finset ℕ
abbrev LocalGate := LocalName × LocalName

def maskName {d : ℕ} (s : Finset (Fin d)) : Finset ℕ :=
  s.map ⟨Fin.val,Fin.val_injective⟩

def leafName {d r : ℕ} : LeafWire d r → LocalName
  | .inl a => (false,maskName a.val)
  | .inr b => (true,maskName b)

def gateEnds {W α : Type} (f : W → α) (g : CNOT W) := (f g.control,f g.target)

def leafTrace (x : TaskCode) :=
  (generateLeaf x.dim x.cap).value.map (List.map (gateEnds leafName))

noncomputable section

abbrev TerminalSpace (t : Task) := t.Out ⊕ Empty

def terminalName (t : Task) : t.In ⊕ TerminalSpace t → LocalName
  | .inl a => (false,maskName ((renameActive t.order t.cap).symm a).val)
  | .inr (.inl b) => (true,maskName ((renameSet t.order).symm b))
  | .inr (.inr e) => nomatch e

theorem terminalName_injective (t : Task) : Function.Injective (terminalName t) := by
  have hi : Function.Injective (maskName (d := t.dim)) := by
    intro x y h
    exact Finset.map_injective _ h
  rintro (a|b|e) (c|d|f) h <;> try contradiction
  · exact congrArg Sum.inl ((renameActive t.order t.cap).symm.injective
      (Subtype.ext (hi (congrArg Prod.snd h))))
  · cases h
  · cases h
  · exact congrArg (fun s => Sum.inr (Sum.inl s))
      ((renameSet t.order).symm.injective (hi (congrArg Prod.snd h)))

theorem terminalCircuit (t : Task) :
    ∃ A : CleanAddition t.value Empty,
      A.layers.length = 2*t.dim+1 ∧
      A.layers.flatten.length ≤ (2*t.dim+1)*t.volume ∧
      A.layers = CNOT.embedLayers (leafRename t.cap t.order) (leafAdder t.dim t.cap).layers ∧
      A.layers.map (List.map (gateEnds (terminalName t))) = leafTrace (taskCode t false) := by
  obtain ⟨A,hd,hg,he⟩ := directOn t.cap t.order
  refine ⟨A,hd,hg.trans ?_,he,?_⟩
  · change 2*(t.dim*t.volume)+Fintype.card t.In ≤ _
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add_left t.inputSize _
  · let e := ((Equiv.refl (Active (Fin t.dim) t.cap)).sumCongr
      (Equiv.sumEmpty (Finset (Fin t.dim)) Empty).symm).toEmbedding
    let f := leafRename t.cap t.order
    have h (x : LeafWire t.dim t.cap) : terminalName t (f (e x)) = leafName x := by
      rcases x with x|x
      · exact congrArg (fun a : Active (Fin t.dim) t.cap => (false,maskName a.val))
          ((renameActive t.order t.cap).symm_apply_apply x)
      · exact congrArg (fun b : Finset (Fin t.dim) => (true,maskName b))
          ((renameSet t.order).symm_apply_apply x)
    rw [he,leafTrace,(generateLeaf_spec _ _).1]
    change (CNOT.embedLayers f (CNOT.embedLayers e (leafLayers t.dim t.cap))).map _ = _
    simp only [CNOT.embedLayers,List.map_map,Function.comp_def,gateEnds,CNOT.embed,taskCode]
    apply List.map_congr_left
    intro l _
    apply List.map_congr_left
    intro g _
    exact Prod.ext (h g.control) (h g.target)

end
end QLDPCEncoding.AdditiveFFT
