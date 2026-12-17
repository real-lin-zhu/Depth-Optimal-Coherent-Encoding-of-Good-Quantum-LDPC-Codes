import QLDPCEncoding.LayerStream

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open EvalTree FastLine.NumericRows

variable {t : Task}

abbrev Pair (c : CompiledTree t) :=
  PreparePass t.In c.preBank.index.carrier × ReturnPass t.Out c.postBank.index.carrier

def cost {W : Type} (ls : List (List (CNOT W))) :=
  1+ls.length+ls.flatten.length

def join (s : ConnectedNode t) (cs : ∀ i, CompiledTree (s.children i))
    (p : ∀ i, Pair (cs i)) (L n w : ℕ) : Counted (Pair (.split s cs)) :=
  let a := weave s.visit (fun i => (p i).1.2) (downDepth L (n-1)) w
  let b := weave s.visit (fun i => (p i).2.2) ((n-1)*combineDepth L) w
  let x := (Pass.start s.prepare).link a.value
  let y := b.value.link (Pass.start s.restore)
  ⟨(⟨_,x⟩,⟨_,y⟩),a.work+b.work + 4*(cost x.layers+cost y.layers)*recordPrice w⟩

def build (L w : ℕ) : {t : Task} → (c : CompiledTree t) → ℕ → Counted (Pair c)
  | _,.leaf t,_ => ⟨(⟨_,Pass.skip t.In⟩,⟨_,Pass.skip t.Out⟩),0⟩
  | _,.split s cs,n =>
    let ps := (VisitIndex.localIndex s.visit).cache fun i =>
      build L w (cs i) (if s.stop i then 0 else n-1)
    let z := join s cs (fun i => (ps i).value) L n w
    ⟨z.value,z.work+(s.visit.items.map fun i => (ps i).work).sum⟩

def passes (L : ℕ) (c : CompiledTree t) (n : ℕ) : Pair c :=
  (c.cachedPrepare L n,c.cachedReturn L n)

theorem build_eq (L w : ℕ) (c : CompiledTree t) (n : ℕ) :
    (build L w c n).value = passes L c n := by
  induction c generalizing n with
  | leaf => rfl
  | split s cs ih =>
    rw [build,passes,CompiledTree.cachedPrepare,CompiledTree.cachedReturn]
    let u := VisitIndex.localIndex s.visit
    let f := fun i => build L w (cs i) (if s.stop i then 0 else n-1)
    have eq : (fun i => (u.cache f i).value) =
        (fun i => passes L (cs i) (if s.stop i then 0 else n-1)) := by
      rw [u.cache_eq f]
      exact funext fun i => ih i _
    erw [eq,u.cache_eq (fun i => (cs i).cachedPrepare L (if s.stop i then 0 else n-1)),
      u.cache_eq (fun i => (cs i).cachedReturn L (if s.stop i then 0 else n-1))]
    simp only [join,weave_eq,passes]
    rfl

def price (L B : ℕ) {c : CompiledTree t} (p : Pair c) :=
  quota (downDepth L B) p.1.2.layers + quota (B*combineDepth L) p.2.2.layers

theorem step_cost {W : Type} (ls : List (List (CNOT W))) {d : ℕ} (hd : 1 ≤ d) :
    cost ls + d ≤ 2*quota d ls := by
  unfold cost quota layerReads
  nlinarith

theorem quota_mono {W : Type} (ls : List (List (CNOT W))) {d e : ℕ} (h : d ≤ e) :
    quota d ls ≤ quota e ls := by unfold quota layerReads; gcongr

theorem join_cost (s : ConnectedNode t) (cs : ∀ i, CompiledTree (s.children i))
    (p : ∀ i, Pair (cs i)) (L n w B : ℕ) (hn : n ≤ B) (hb : 1 ≤ B) :
    let z := join s cs p L n w
    z.work ≤ (8*price L B z.value +
      (s.visit.items.map (fun i => price L B (p i))).sum)*recordPrice w := by
  let a := downDepth L (n-1)
  let b := (n-1)*combineDepth L
  have ha : a ≤ downDepth L B := Nat.mul_le_mul_right _ (by omega : n-1 ≤ B)
  have hc : b ≤ B*combineDepth L := Nat.mul_le_mul_right _ (by omega : n-1 ≤ B)
  have hu := weave_work s.visit (fun i => (p i).1.2) a w
  have hv := weave_work s.visit (fun i => (p i).2.2) b w
  have hl (xs : List s.labels.carrier) :
      (xs.map (fun i => quota a (p i).1.2.layers)).sum +
      (xs.map (fun i => quota b (p i).2.2.layers)).sum ≤
      (xs.map (fun i => price L B (p i))).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [add_add_add_comm]
      exact Nat.add_le_add (Nat.add_le_add (quota_mono _ ha) (quota_mono _ hc)) ih
  intro z
  have h₁ := step_cost z.value.1.2.layers
    (show 1 ≤ downDepth L B by unfold downDepth; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h₂ := step_cost z.value.2.2.layers
    (show 1 ≤ B*combineDepth L by unfold combineDepth; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  apply (Nat.add_le_add_right (Nat.add_le_add hu hv)
    (4*(cost z.value.1.2.layers+cost z.value.2.2.layers)*recordPrice w)).trans
  rw [← add_mul,← add_mul]
  apply Nat.mul_le_mul_right
  have := hl s.visit.items
  unfold price at *
  omega

theorem build_work (L w B : ℕ) (hb : 1 ≤ B) (c : CompiledTree t) (n : ℕ) (hn : n ≤ B) :
    let z := build L w c n
    z.work + price L B z.value * recordPrice w ≤
      9*c.passWork L B n*recordPrice w := by
  induction c generalizing n with
  | leaf t =>
    intro z
    have h : price L B z.value = (CompiledTree.leaf t).passWork L B n := by
      rw [CompiledTree.passWork.eq_def]
      rfl
    rw [h]
    exact (zero_add _).le.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  | split s cs ih =>
    let k := fun i => if s.stop i then 0 else n-1
    let f := fun i => build L w (cs i) (k i)
    let u := VisitIndex.localIndex s.visit
    let p := fun i => (u.cache f i).value
    let j := join s cs p L n w
    have hj := join_cost s cs p L n w B hn hb
    let r := recordPrice w
    let a := fun i => (cs i).passWork L B (k i)
    have hs (xs : List s.labels.carrier) :
        (xs.map fun i => (u.cache f i).work).sum +
          (xs.map fun i => price L B (p i)).sum*r ≤ 9*(xs.map a).sum*r := by
      unfold p
      rw [u.cache_eq f]
      induction xs with
      | nil => simp
      | cons i xs h =>
        simp only [List.map_cons,List.sum_cons,mul_add 9,add_mul]
        rw [add_add_add_comm]
        exact Nat.add_le_add (ih i (k i) (by unfold k; split <;> omega)) h
    have hv : j.value = passes L (.split s cs) n := build_eq L w (.split s cs) n
    have hp : (CompiledTree.split s cs).passWork L B n =
        price L B j.value + (s.visit.items.map a).sum := by
      rw [hv,CompiledTree.passWork.eq_def]
      simp only [price,passes,quota,a,k,mul_add]
      ac_rfl
    rw [hp]
    change j.work + (s.visit.items.map fun i => (u.cache f i).work).sum +
      price L B j.value*r ≤ _
    have hh : j.work ≤ (8*price L B j.value +
        (s.visit.items.map (fun i => price L B (p i))).sum)*r := hj
    have := hs s.visit.items
    rw [add_mul,mul_assoc 8] at hh
    rw [mul_add 9,add_mul,mul_assoc 9,mul_assoc 9]
    rw [mul_assoc 9] at this
    unfold r at *
    omega

end QLDPCEncoding.AdditiveFFT.LayerStream
