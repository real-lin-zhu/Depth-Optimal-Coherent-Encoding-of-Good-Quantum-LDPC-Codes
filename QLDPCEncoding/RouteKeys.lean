import QLDPCEncoding.ReadoutKeys

namespace QLDPCEncoding.AdditiveFFT.WireOrder.Routing
open BitListing FastLine.NumericRows
variable {X Y : Type} {o : WireOrder X} {e : X ≃ Y} {n : ℕ}
    (r : Routing o e) (place : Y ↪ Fin n) (w : ℕ)

def routeKeys (ks : List (List (ℕ × ℕ))) :=
  let t := resolveRows w id (r.sources place) ks
  (⟨t.value,o.directoryWork w+t.work⟩ : Counted _)

theorem routeKeys_eq (ls : List (List (CNOT X))) :
    r.routeKeys place w (points o.code ls) = r.routeLayers place w ls := by
  simp only [routeKeys,routeLayers,resolveRows,points,← List.map_flatten,List.map_map,
    Function.comp_def,List.length_map,id_eq]

end QLDPCEncoding.AdditiveFFT.WireOrder.Routing

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT BitListing FastLine TailProjection
variable {I J B P : Type} {n : ℕ} [Fintype I] [Fintype J] [Fintype B]
    (lines : Fin (Fintype.card B) ≃ B) (left : Fin (Fintype.card I) ≃ I)
    (right : Fin (Fintype.card J) ≃ J) (e : B × (I ⊕ J) ≃ P)
    (dest : P ≃ Fin n) (w : ℕ)
    {W : Type} [Fintype W] (o : WireOrder W)
    (fit : 2*Fintype.card J+Fintype.card W ≤ (Fintype.card B-1)*(Fintype.card I+Fintype.card J))

def routeKeySchedule (ks : List (List (ℕ × ℕ))) :
    Counted (List (List (Fin n × Fin n))) := do
  let rs ← Counted.scan (sites lines) fun b =>
    (routed left right o).routeKeys
      (numberedPlacement lines left right (Equiv.refl _) fit e b dest) w ks
  (⟨rs.flatMap (fun x => Option.getD x []),
    Fintype.card B*(1+ks.length+ks.flatten.length)*(4*w+4)⟩ : Counted _)

theorem routeKeySchedule_eq (ls : List (List (CNOT (Wire I J W)))) :
    routeKeySchedule lines left right e dest w o fit
      (NumericRows.points (tags left right o).code ls) =
      routeSchedule lines left right e dest w o fit ls := by
  simp only [routeKeySchedule,routeSchedule,routedLine,WireOrder.Routing.routeKeys_eq]
  simp only [NumericRows.points,List.length_map,← List.map_flatten]

def targetList (k : ℕ) : List (Wire I J (Fin k)) :=
  let a := (WireOrder.numbered left).items
  let b := (WireOrder.numbered right).items
  a.map Sum.inl ++ (b.map Sum.inl ++ (b.map Sum.inl ++
    (b.map Sum.inl ++ (List.finRange k).map Sum.inr).map Sum.inr).map Sum.inr).map Sum.inr

omit [Fintype W] in
theorem indexed_targets {k : ℕ} (h : o.items.length = k) :
    (indexed o h).targets = List.finRange k := by
  subst k
  rfl

theorem targetList_eq :
    (routed left right o).targets = targetList left right (Fintype.card W) := by
  simp only [routed,WireOrder.Routing.append,indexed_targets]
  rfl

def routeDirectory (block : KeyBlock) {k : ℕ}
    (hk : 2*Fintype.card J+k ≤ (Fintype.card B-1)*(Fintype.card I+Fintype.card J))
    (ks : (List (List (ℕ × ℕ)))) : Counted (List (List (Fin n × Fin n))) := do
  let a := (WireOrder.numbered left).scan
  let b := (WireOrder.numbered right).scan
  let d := a.append (b.append (b.append (b.append block)))
  let rs ← Counted.scan (sites lines) fun i =>
    let place := numberedPlacement lines left right (Equiv.refl _) hk e i dest
    let src := ((targetList left right k).map place).zip d.keys
    let t := resolveRows w id src ks
    (⟨t.value,(d.work+6*(1+d.keys.length))*(w+1)^2+t.work⟩ : Counted _)
  (⟨rs.flatMap (fun x => Option.getD x []),
    Fintype.card B*(1+ks.length+ks.flatten.length)*(4*w+4)⟩ : Counted _)

theorem routeDirectory_eq (ks : (List (List (ℕ × ℕ)))) :
    routeDirectory lines left right e dest w o.scan fit ks =
      routeKeySchedule lines left right e dest w o fit ks := by
  simp only [routeDirectory,routeKeySchedule,WireOrder.Routing.routeKeys,
    WireOrder.Routing.sources,targetList_eq]
  rfl

variable (xs : EdgeList I J)
def placeKeys (z : NumericRows) : Option (Counted (List (List (Fin n × Fin n)))) :=
  if h : 2*Fintype.card J + z.directory.keys.length ≤
      (Fintype.card B-1)*(Fintype.card I+Fintype.card J) then
    some (routeDirectory lines left right e dest w z.directory h (readoutKeys left right xs z))
  else none

theorem placeKeys_eq [DecidableEq J] (c : TailImage J) :
    placeKeys lines left right e dest w xs (NumericRows.ofRows (numericOrder right) c) =
      routePlaced lines left right e dest w xs c := by
  have he : (NumericRows.ofRows (numericOrder right) c).directory.keys.length =
      Fintype.card c.1.carrier := c.1.order.scan_length.trans c.1.order.length
  unfold placeKeys routePlaced
  simp only [he]
  split
  · rw [← readoutKeys_eq]
    exact congrArg some ((routeDirectory_eq lines left right e dest w c.1.order _ _).trans
      (routeKeySchedule_eq lines left right e dest w c.1.order _ _))
  · rfl

end QLDPCEncoding.SparseReadout
