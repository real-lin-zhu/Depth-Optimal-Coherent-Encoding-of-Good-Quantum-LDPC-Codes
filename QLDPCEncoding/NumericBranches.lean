import QLDPCEncoding.NumericDyadic
import QLDPCEncoding.FastKernel

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT TailProjection

def correct (n : ℕ) (a l p h : NumericRows) :=
  let w := plus n (identity n) (compose n l a)
  let v := compose n w p
  let e := plus n w (compose n v a)
  plus n (plus n l v) (compose n e h)

def seed (n : ℕ) (a l h : NumericRows) (j k : ℕ) :=
  correct n a l (dyadic n a (j+k)) h

def recurse (n : ℕ) (a l h b : NumericRows) (k : ℕ) :=
  correct n a l (compose n (dyadic n (compose n b a) k) b) h

variable {I K : Type} [Fintype I] [DecidableEq I] (o : VisitOrder I)
    (a l h b : TailImage I)

theorem correct_spec (p : TailImage I) : ofRows o (correctionRows o a l p h) =
    correct o.items.length (ofRows o a) (ofRows o l) (ofRows o p) (ofRows o h) := by
  simp only [correctionRows,correct,plus_spec,compose_spec,identity_spec]

theorem seed_spec (j k : ℕ) : ofRows o (seedRows o a l h j k) =
    seed o.items.length (ofRows o a) (ofRows o l) (ofRows o h) j k := by
  rw [seedRows,correct_spec,dyadic_spec]
  rfl

theorem recurse_spec (k : ℕ) : ofRows o (recursiveRows o a l h b k) =
    recurse o.items.length (ofRows o a) (ofRows o l) (ofRows o h) (ofRows o b) k := by
  rw [recursiveRows,correct_spec,compose_spec,dyadic_spec,compose_spec]
  rfl

/-- Each copy uses the kernel index as its least significant digit
on the data wires and as the leading digit on the workspace. -/
def liftIndex (n q s k i : ℕ) :=
  if i < 2*n then k+q*i else 2*(n*q)+(i-2*n+s*k)

/-- Avoid traversing the kernel on a padding layer. -/
def liftLayer (n q s : ℕ) (l : List (ℕ × ℕ)) :=
  if l.isEmpty then [] else
    (List.range q).flatMap fun k =>
      l.map (Prod.map (liftIndex n q s k) (liftIndex n q s k))

theorem liftLayer_eq (n q s : ℕ) (l : List (ℕ × ℕ)) :
    liftLayer n q s l = (List.range q).flatMap fun k =>
      l.map (Prod.map (liftIndex n q s k) (liftIndex n q s k)) := by
  cases l <;> simp [liftLayer]

theorem liftLayer_visits (n q s : ℕ) (l : List (ℕ × ℕ)) :
    (if l.isEmpty then 0 else q) ≤ (liftLayer n q s l).length := by
  rw [liftLayer_eq]
  simp only [List.length_flatMap,List.length_map,List.map_const',List.length_range,
    List.sum_replicate,smul_eq_mul]
  cases l with
  | nil => simp
  | cons x xs => exact Nat.le_mul_of_pos_right _ (by simp)

def lift (n q : ℕ) (a : NumericRows) : NumericRows :=
  ⟨q*a.span,a.layers.map (liftLayer n q a.span),
    (KeyBlock.raw q (List.range q)).product a.directory⟩

variable [Fintype K] [DecidableEq K] (ko : VisitOrder K)
def pairOrder := ((WireOrder.labels o).pairs (WireOrder.labels ko)).toVisitOrder

omit [Fintype I] [Fintype K] in
theorem pair_code (i : I) (k : K) :
    (WireOrder.labels (pairOrder o ko)).code (i,k) =
      (WireOrder.labels ko).code k + ko.items.length*(WireOrder.labels o).code i := by
  have hx : Ordinals o o.items.length (WireOrder.labels o).code := (WireOrder.labels o).scan_keys.symm
  have hy : Ordinals ko ko.items.length (WireOrder.labels ko).code := (WireOrder.labels ko).scan_keys.symm
  exact (Ordinals.pairs (x := WireOrder.labels o) (y := WireOrder.labels ko) hx hy).code (i,k)

def copied (k : K) : AdditionWires I I a.1.carrier → AdditionWires (I × K) (I × K) (K × a.1.carrier)
  | .inl i => .inl (i,k)
  | .inr (.inl i) => .inr (.inl (i,k))
  | .inr (.inr i) => .inr (.inr (k,i))

omit [Fintype I] in
theorem liftIndex_spec (k : K) (i : AdditionWires I I a.1.carrier) :
    (order (pairOrder o ko) (columns ko a)).code (copied a k i) =
      liftIndex o.items.length ko.items.length a.1.order.tag.bound
        ((WireOrder.labels ko).code k) ((order o a).code i) := by
  let n := o.items.length
  let q := ko.items.length
  let s := a.1.order.tag.bound
  let t := (WireOrder.labels ko).code k
  let f := (WireOrder.labels o).code
  let r := WireOrder.labels (pairOrder o ko)
  have hr : (pairOrder o ko).items.length = n*q :=
    WireOrder.pairs_size (WireOrder.labels o) (WireOrder.labels ko)
  rcases i with i|j|v
  · change r.code (i,k) = liftIndex n q s t (f i)
    have ht : f i < n := label_lt o i
    rw [liftIndex,if_pos (by omega)]
    exact pair_code o ko i k
  · change (pairOrder o ko).items.length + r.code (j,k) = liftIndex n q s t (n+f j)
    have ht : f j < n := label_lt o j
    rw [hr,liftIndex,if_pos (by omega)]
    unfold r
    rw [pair_code]
    unfold t f n q
    ring
  · let z := a.1.order.code v
    let p := (pairOrder o ko).items.length
    change p+(p+(z+s*t)) = liftIndex n q s t (n+(n+z))
    unfold p
    rw [hr,liftIndex,if_neg (by omega)]
    omega

theorem lift_spec : ofRows (pairOrder o ko) (columns ko a) =
    lift o.items.length ko.items.length (ofRows o a) := by
  let g := (order (pairOrder o ko) (columns ko a)).code
  let e := Equiv.prodComm K I
  let d := (Equiv.prodSumDistrib K I (I ⊕ a.1.carrier)).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib K I a.1.carrier))
  let u := (e.sumCongr (e.sumCongr (Equiv.refl (K × a.1.carrier)))).toEmbedding
  have he : ko.items.map (WireOrder.labels ko).code = List.range ko.items.length :=
    (WireOrder.labels ko).scan_keys.symm
  unfold ofRows lift
  congr 1
  change points g (CNOT.embedLayers u (CNOT.embedLayers d.toEmbedding (CNOT.parallelOn ko.items a.2))) = _
  erw [points,CNOT.embedLayers,CNOT.embedLayers,CNOT.parallelOn,List.map_map,List.map_map,List.map_map]
  change a.2.map (fun l => ((ko.items.flatMap fun k => l.map
    (fun c => CNOT.embed (CNOT.fiberPlacement k) c)).map (CNOT.embed d.toEmbedding)).map (CNOT.embed u) |>.map
      (fun c => (g c.control,g c.target))) = _
  rw [funext (liftLayer_eq o.items.length ko.items.length a.1.order.tag.bound)]
  erw [← he]
  dsimp only [points]
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro k _
  apply List.map_congr_left
  intro c _
  have eq (i : AdditionWires I I a.1.carrier) :
      g (u (d (k,i))) = liftIndex o.items.length ko.items.length a.1.order.tag.bound
        ((WireOrder.labels ko).code k) ((order o a).code i) := by
    have hc : u (d (k,i)) = copied a k i := by rcases i with i|i|i <;> rfl
    rw [hc]
    exact liftIndex_spec o a ko k i
  exact Prod.ext (eq c.control) (eq c.target)

end QLDPCEncoding.FastLine.NumericRows
