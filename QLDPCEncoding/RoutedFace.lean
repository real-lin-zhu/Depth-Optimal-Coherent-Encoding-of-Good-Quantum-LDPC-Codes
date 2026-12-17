import QLDPCEncoding.RoutedSchedule
import QLDPCEncoding.FaceSchedule

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

    {N : ℕ} (dest : Face A A G ≃ Fin N) (w : ℕ)

def numericShear (right : Bool) :=
  let e := (Equiv.refl A).prodCongr (D.wires s G)
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  routePlaced labels (cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go)))
    (cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go)))
    (if right then e else e.trans (exchange A G)) dest w (D.loadRows s rows labels go gen right)
    (if right then relabelRows f c else c)

def shearCost (right : Bool) :=
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  let t := if right then relabelRows f c else c
  let l := cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go))
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  scheduleCost (B := A) l r w t.1.order (orderedRead
    (D.loadRows s rows labels go gen right) (WireOrder.numbered r).toVisitOrder t.2)

theorem numericShear_spec (right : Bool) (hn : 0 < N) {ls}
    (hl : D.shear s rows labels go gen c right = some ls) :
    ∃ y, D.numericShear s rows labels go gen c dest w right = some y ∧
      y.value = ls.map (List.map (point dest)) ∧ y.work ≤ D.shearCost s rows labels go gen c w right :=
  routePlaced_spec _ _ _ _ dest w _ _ hn hl

def transposePairs (ls : List (List (Fin N × Fin N))) :=
  ls.reverse.map fun l => l.reverse.map Prod.swap

theorem transposePoints (ls : List (List (CNOT (Face A A G)))) :
    (CNOT.transposeLayers ls).map (List.map (point dest)) =
      transposePairs (ls.map (List.map (point dest))) := by
  simp only [CNOT.transposeLayers,transposePairs,List.map_reverse,List.map_map,Function.comp_def]
  rfl

variable {J : Matrix I A Bit} (E : PivotPattern flip J) (q : E.Split)
    (u : LocalPlan D.localChange⁻¹) (v : LocalPlan E.localChange)
    (x z : TailImage (I × G))

def numericFace : Option (Counted (List (List (Fin N × Fin N)))) := do
  let a ← D.numericShear s rows labels go gen x dest w false
  let b ← E.numericShear q rows labels go (fun i => (gen i)⁻¹) z dest w true
  let o := (WireOrder.numbered (finProdFinEquiv.symm.trans (labels.prodCongr go))).toVisitOrder
  let l := u.spread o (Equiv.prodComm _ _)
  let r := v.spread o (rightPlacement A G)
  let out := transposePairs a.value ++ (transposePairs (l.map (List.map (point dest))) ++
    (b.value ++ r.map (List.map (point dest))))
  return ⟨out,a.work+b.work+(1+out.length+out.flatten.length)*(12*w+12)⟩

theorem numericFace_spec (hn : 0 < N) {ls}
    (hl : D.faceSchedule E s q u v rows labels go gen x z = some ls) :
    ∃ y, D.numericFace s rows labels go gen dest w E q u v x z = some y ∧
      y.value = ls.map (List.map (point dest)) ∧
      y.work ≤ D.shearCost s rows labels go gen x w false +
        E.shearCost q rows labels go (fun i => (gen i)⁻¹) z w true +
        (1+ls.length+ls.flatten.length)*(12*w+12) := by
  unfold faceSchedule at hl
  obtain ⟨a,ha,hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨b,hb,hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨a',ea,va,wa⟩ := D.numericShear_spec s rows labels go gen x dest w false hn ha
  obtain ⟨b',eb,vb,wb⟩ := E.numericShear_spec q rows labels go _ z dest w true hn hb
  unfold numericFace
  rw [ea,eb]
  refine ⟨_,rfl,?_,?_⟩
  · cases hl
    simp only [va,vb,List.map_append,transposePoints]
  · cases hl
    simp only [va,vb,← transposePoints,← List.map_append,List.length_map,← List.map_flatten]
    exact Nat.add_le_add_right (Nat.add_le_add wa wb) _

end QLDPCEncoding.PivotPattern
