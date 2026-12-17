import QLDPCEncoding.DegreeTailEvaluation
import QLDPCEncoding.WireDirectory

namespace QLDPCEncoding.AdditiveFFT.EvaluationLayers
open BitListing

variable {m : ℕ} {I : Type} [DecidableEq I] (order : Fin m ≃ I)
  {E : Finset (Finset I)} (p : EvaluationLayers E)

def support (E : Finset (Finset I)) : WireOrder E :=
  WireOrder.raw (supportOrder order E) inferInstance ((WireTag.masks order).restrict (fun s => s ∈ E))

def forwardOrder :=
  (support order E).append ((WireOrder.masks order).append p.workspace.order)

def backwardOrder :=
  (WireOrder.masks order).append ((support order E).append
    ((WireOrder.masks order).append ((support order E).append p.workspace.order)))

def exportBoth (w : ℕ) :=
  ((p.forwardOrder order).writeLayers w p.forward,
    (p.backwardOrder order).writeLayers w p.backward)

theorem exportBoth_spec (w : ℕ) :
    let a := p.forwardOrder order
    let b := p.backwardOrder order
    let z := p.exportBoth order w
    z.1.value = some (layered (gate a.position) p.forward).value ∧
    z.2.value = some (layered (gate b.position) p.backward).value ∧
    z.1.work + z.2.work ≤
      (a.directoryWork w + outputBudget w a.items.length p.forward.flatten.length p.forward.length a.items.length) +
      (b.directoryWork w + outputBudget w b.items.length p.backward.flatten.length p.backward.length b.items.length) := by
  have ha : 0 < (p.forwardOrder order).items.length :=
    List.length_pos_of_mem ((p.forwardOrder order).all (.inr (.inl ∅)))
  have hb : 0 < (p.backwardOrder order).items.length :=
    List.length_pos_of_mem ((p.backwardOrder order).all (.inl ∅))
  obtain ⟨ea,ca⟩ := (p.forwardOrder order).writeLayers_spec ha w p.forward
  obtain ⟨eb,cb⟩ := (p.backwardOrder order).writeLayers_spec hb w p.backward
  exact ⟨ea,eb,Nat.add_le_add ca cb⟩

end QLDPCEncoding.AdditiveFFT.EvaluationLayers
