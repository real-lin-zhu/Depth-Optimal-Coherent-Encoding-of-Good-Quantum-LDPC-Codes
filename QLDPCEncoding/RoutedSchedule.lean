import QLDPCEncoding.RoutedLine

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT BitListing TailProjection
variable {I J B P : Type} {n : ℕ} [Fintype I] [Fintype J] [Fintype B]
    (lines : Fin (Fintype.card B) ≃ B) (left : Fin (Fintype.card I) ≃ I)
    (right : Fin (Fintype.card J) ≃ J) (e : B × (I ⊕ J) ≃ P)
    (dest : P ≃ Fin n) (w : ℕ)

def point (g : CNOT P) := (dest g.control,dest g.target)

variable {W : Type} [Fintype W] (o : WireOrder W)
    (fit : 2*Fintype.card J+Fintype.card W ≤ (Fintype.card B-1)*(Fintype.card I+Fintype.card J))
    (L : List (List (CNOT (Wire I J W))))

def routeSchedule : Counted (List (List (Fin n × Fin n))) := do
  let rs ← Counted.scan (sites lines) fun b => routedLine lines left right o fit e b dest w L
  (⟨rs.flatMap (fun x => Option.getD x []),
    Fintype.card B*(1+L.length+L.flatten.length)*(4*w+4)⟩ : Counted _)

def scheduleCost :=
  let t := tags left right o
  Fintype.card B*(t.directoryWork w+resolveBudget w L.flatten.length L.length t.size)+
    Fintype.card B*(1+L.length+L.flatten.length)*(4*w+4)

theorem routeSchedule_spec (hn : 0 < n) :
    let z := routeSchedule lines left right e dest w o fit L
    let work := (o.position.trans (finCongr o.length)).symm
    z.value = (scheduleLayers lines left right work e fit L).map (List.map (point dest)) ∧
    z.work ≤ scheduleCost (B := B) left right w o L := by
  constructor
  · simp only [routeSchedule,Counted.bind_value,Counted.scan_value,List.flatMap_map,
      Function.comp_def,(routedLine_spec lines left right o fit e _ dest w L hn).1,
      Option.getD_some,scheduleLayers,List.map_flatMap,CNOT.embedLayers,List.map_map]
    rfl
  · have h := Counted.scan_work_le (sites lines)
      (fun b => routedLine lines left right o fit e b dest w L) _
      (fun b _ => (routedLine_spec lines left right o fit e b dest w L hn).2)
    rw [show (sites lines).length = Fintype.card B by simp [sites]] at h
    exact Nat.add_le_add_right h _

theorem tag_cost :
    let t := tags left right o
    t.size = Fintype.card I + 3*Fintype.card J + Fintype.card W ∧
    t.visits ≤ o.visits + 16*(1+t.size) := by
  simp only [tags,WireOrder.append_size,WireOrder.append_visits,
    (WireOrder.numbered_cost left).1,(WireOrder.numbered_cost left).2,
    (WireOrder.numbered_cost right).1,(WireOrder.numbered_cost right).2]
  have h : o.size = Fintype.card W := o.length
  omega

include fit in
theorem scheduleCost_le [Nonempty B]
    (hw : Nat.clog 2 (L.flatten.length+(tags left right o).size) ≤ w) :
    let n := Fintype.card B*(Fintype.card I+Fintype.card J)
    scheduleCost (B := B) left right w o L ≤
      64*Fintype.card B*(1+n+L.flatten.length+L.length+o.visits)*(1+w)^2 := by
  intro n
  let t := tags left right o
  obtain ⟨ht,hv⟩ := tag_cost left right o
  have hs : t.size ≤ n := by
    have hb : 0 < Fintype.card B := Fintype.card_pos
    have he : n = (Fintype.card B-1)*(Fintype.card I+Fintype.card J) +
        (Fintype.card I+Fintype.card J) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hb]
    unfold t
    omega
  have hd : t.directoryWork w ≤ (o.visits+22*(1+n))*(w+1)^2 := by
    unfold WireOrder.directoryWork
    rw [WireOrder.scan_length]
    exact Nat.mul_le_mul_right _ (by unfold t at *; omega)
  have hf : fetchBudget w (L.flatten.length+t.size) ≤
      (L.flatten.length+n)*((10*w+10)*(w+1)) := by
    unfold fetchBudget
    exact Nat.mul_le_mul (Nat.add_le_add_left hs _) (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hw) _))
  unfold scheduleCost resolveBudget
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card B)
    (Nat.add_le_add hd (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hf) _))) _).trans
  ring_nf
  omega

variable
    (xs : EdgeList I J) (a : TailImage J)

def routePlaced : Option (Counted (List (List (Fin n × Fin n)))) :=
  if h : 2*Fintype.card J + Fintype.card a.1.carrier ≤
      (Fintype.card B-1)*(Fintype.card I+Fintype.card J) then
    some (routeSchedule lines left right e dest w a.1.order h
      (orderedRead xs (WireOrder.numbered right).toVisitOrder a.2))
  else none

theorem routePlaced_spec (hn : 0 < n) {layers}
    (hl : placeLines lines left right e xs a = some layers) :
    ∃ z, routePlaced lines left right e dest w xs a = some z ∧
      z.value = layers.map (List.map (point dest)) ∧
      z.work ≤ scheduleCost (B := B) left right w a.1.order
        (orderedRead xs (WireOrder.numbered right).toVisitOrder a.2) := by
  unfold placeLines at hl
  split at hl
  · rename_i h
    cases hl
    rw [routePlaced,dif_pos h]
    exact ⟨_,rfl,routeSchedule_spec lines left right e dest w _ h _ hn⟩
  · contradiction

end QLDPCEncoding.SparseReadout
