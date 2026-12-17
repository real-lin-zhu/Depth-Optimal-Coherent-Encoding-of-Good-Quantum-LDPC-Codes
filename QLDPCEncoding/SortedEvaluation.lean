import QLDPCEncoding.MaskNumbers
import QLDPCEncoding.EvaluatorBudget

namespace QLDPCEncoding.AdditiveFFT
open BitListing

def writeKeys {X : Type} (w : ℕ) (o : WireOrder X) (b : KeyBlock)
    (ls : List (List (CNOT X))) : Counted (Option (List Bool)) :=
  let table := (List.finRange b.keys.length).zip b.keys
  let r := outputRows w o.code table (ls.map (List.map fun g => (g.control,g.target)))
  ⟨r.value,(b.work + 6*(1+b.keys.length))*(w+1)^2 + r.work⟩

private theorem reindexRows {X : Type} {n m : ℕ} (h : n = m)
    (w : ℕ) (f : X → ℕ) (xs : List ℕ) (ls : List (List (X × X))) :
    outputRows w f ((List.finRange n).zip xs) ls =
      outputRows w f (((List.finRange n).map (Fin.cast h)).zip xs) ls := by
  cases h
  simp

theorem writeKeys_eq {X : Type} (w : ℕ) (o : WireOrder X) (ls : List (List (CNOT X))) :
    writeKeys w o o.scan ls = o.writeLayers w ls := by
  unfold writeKeys WireOrder.writeLayers WireOrder.directory
  dsimp only
  rw [reindexRows (show o.scan.keys.length = o.items.length from o.scan_length)]
  rfl

variable {I : Type} [DecidableEq I] {m : ℕ} (e : Fin m ≃ I)
    {E : Finset (Finset I)} (xs : VisitOrder E)

def exportSorted (p : EvaluationLayers E) :
    Counted (Option (List Bool) × Option (List Bool)) := do
  let keys ← supportKeys e xs
  let masks := KeyBlock.raw (2^m) (List.range (2^m))
  let source := KeyBlock.raw (2^m) keys
  let scratch := p.workspace.order.scan
  let a := source.append (masks.append scratch)
  let b := masks.append (source.append (masks.append (source.append scratch)))
  let f ← writeKeys (evaluatorWidth m) (p.forwardOrder e) a p.forward
  let t ← writeKeys (evaluatorWidth m) (p.backwardOrder e) b p.backward
  pure (f,t)

theorem exportSorted_eq (p : EvaluationLayers E) :
    let z := p.exportBoth e (evaluatorWidth m)
    exportSorted e xs p = ⟨(z.1.value,z.2.value),(supportKeys e xs).work +
      (z.1.work + z.2.work)⟩ := by
  have ha : KeyBlock.raw (2^m) (List.range (2^m)) = (WireOrder.masks e).scan := by
    rw [← maskNumbers e]
    rfl
  have hb : KeyBlock.raw (2^m) (supportKeys e xs).value =
      (EvaluationLayers.support e E).scan := by
    rw [(supportKeys_spec e xs).1]
    rfl
  let w := evaluatorWidth m
  have ext {A : Type} (u v : Counted A) : u.value = v.value → u.work = v.work → u = v := by
    cases u; cases v; simp; exact And.intro
  unfold exportSorted
  apply ext
  · simp only [Counted.bind_value,Counted.pure_value,ha,hb]
    exact congrArg₂ Prod.mk (congrArg Counted.value (writeKeys_eq w (p.forwardOrder e) p.forward))
      (congrArg Counted.value (writeKeys_eq w (p.backwardOrder e) p.backward))
  · simp only [Counted.bind_work,Counted.pure_work,Nat.add_zero,ha,hb]
    exact congrArg ((supportKeys e xs).work + ·)
      (congrArg₂ Nat.add (congrArg Counted.work (writeKeys_eq w (p.forwardOrder e) p.forward))
        (congrArg Counted.work (writeKeys_eq w (p.backwardOrder e) p.backward)))

theorem exportSorted_spec [Fintype I] {k L : ℕ} {D : ℝ}
    (he : ∀ a ∈ E, a.card ≤ k)
    (hi : Fintype.card I = m) (hm : 1 ≤ m) (hL : L = Nat.clog 2 (m+2))
    (hk : D = (m:ℝ)/2-k) (hD : 128*Real.sqrt m*L ≤ D) :
    ∃ p, evaluationLayers e E he = some p ∧
      (exportSorted e xs p).value =
        (some (layered (gate (p.forwardOrder e).position) p.forward).value,
         some (layered (gate (p.backwardOrder e).position) p.backward).value) ∧
      (exportSorted e xs p).work ≤
        2^m * ((5*m+1)*(m+1) + 2*evaluatorOutputFactor m (evaluatorWidth m)) := by
  obtain ⟨p,hp,_,_,_,_,ha,hb,hc⟩ := exportEvaluation e E he hi hm hL hk hD
  refine ⟨p,hp,?_⟩
  rw [exportSorted_eq]
  refine ⟨congrArg₂ Prod.mk ha hb,?_⟩
  have hs : E.card ≤ 2^m := by simpa [hi] using Finset.card_le_univ E
  apply le_trans (Nat.add_le_add ((supportKeys_spec e xs).2.trans
    (Nat.mul_le_mul_right _ hs)) hc)
  exact le_of_eq (by ring)

end QLDPCEncoding.AdditiveFFT
