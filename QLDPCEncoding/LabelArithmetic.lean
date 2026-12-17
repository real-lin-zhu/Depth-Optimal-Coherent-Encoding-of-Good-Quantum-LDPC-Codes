import QLDPCEncoding.MaskNumbers

namespace QLDPCEncoding.AdditiveFFT
open WireOrder
variable {X Y : Type} {n m : ℕ}

/-- A direct formula for a label's ordinal in an enumeration. -/
def Ordinals (o : VisitOrder X) (n : ℕ) (f : X → ℕ) :=
  o.items.map f = List.range n

namespace Ordinals
variable {o : VisitOrder X} {p : VisitOrder Y} {f : X → ℕ} {g : Y → ℕ}

theorem length (h : Ordinals o n f) : o.items.length = n := by
  simpa using congrArg List.length h

theorem code [DecidableEq X] (h : Ordinals o n f) (i : X) :
    (WireOrder.labels o).code i = f i := by
  have he : o.items.map (WireOrder.labels o).code = o.items.map f := by
    rw [show o.items.map f = _ from h,← h.length]
    exact (WireOrder.labels o).scan_keys.symm
  exact List.map_inj_left.mp he i (o.all i)

theorem numbered (e : Fin n ≃ X) :
    Ordinals (WireOrder.numbered e).toVisitOrder n (fun x => (e.symm x).val) := by
  unfold Ordinals
  change (sites e).map _ = _
  simp [sites,List.map_map,Function.comp_def]

theorem masks [DecidableEq X] (e : Fin n ≃ X) :
    Ordinals (WireOrder.masks e).toVisitOrder (2^n) (maskNumber e) :=
  (WireOrder.masks e).scan_keys.symm.trans (maskNumbers e)

private theorem ranges (n m : ℕ) :
    (List.range n).flatMap (fun i => (List.range m).map (fun j => j+m*i)) =
      List.range (n*m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add (n := n*m) (m := m),List.range_succ,List.flatMap_append,ih]
    simp only [List.flatMap_singleton,Nat.add_comm,Nat.mul_comm]

theorem pairs {x : WireOrder X} {y : WireOrder Y}
    (hx : Ordinals x.toVisitOrder n f) (hy : Ordinals y.toVisitOrder m g) :
    Ordinals (x.pairs y).toVisitOrder (n*m) (fun t => g t.2+m*f t.1) := by
  unfold Ordinals at *
  simp only [WireOrder.pairs,VisitOrder.join_map]
  rw [← ranges,← hx,← hy]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  rfl

theorem transport (h : Ordinals o n f) (e : X ≃ Y) (hp : p.items = o.items.map e) :
    Ordinals p n (fun y => f (e.symm y)) := by
  unfold Ordinals
  simpa [hp,List.map_map,Function.comp_def] using (show o.items.map f = _ from h)

end Ordinals
end QLDPCEncoding.AdditiveFFT
