import QLDPCEncoding.NodeAssembly

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open EvalTree FastLine.NumericRows
variable {t : Task} {m L n B w : ℕ}

def finish (s : ConnectedNode t) (work : ℕ)
    (cs : ∀ j, Option (Counted (CompiledTree (s.children j)))) : Option (Counted (CompiledTree t)) :=
    if ok : VisitIndex.complete s.visit cs then
      let a := fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp ok i)
      some ⟨.split s (fun j => (a j).value),work+(s.visit.items.map
        (fun j => (a j).work)).sum⟩
    else none
def mergedTree (w m L : ℕ) : ℕ → (t : Task) → Option (Counted (CompiledTree t))
  | 0,t => some ⟨.leaf t,0⟩
  | n+1,t => do
    let s ← node w m L t
    let u := VisitIndex.localIndex s.value.visit
    let cs := u.cache fun j =>
      if s.value.stop j then some (⟨CompiledTree.leaf (s.value.children j),0⟩ : Counted _)
      else mergedTree w m L n (s.value.children j)
    finish s.value s.work cs

def assembly (L : ℕ) : {t : Task} → CompiledTree t → ℕ
  | _,.leaf _ => 0
  | _,.split s cs => nodeBudget L s + (s.visit.items.map fun i => assembly L (cs i)).sum

def fits (w : ℕ) : {t : Task} → CompiledTree t → Prop
  | _,.leaf _ => True
  | t,.split s cs => t.dim ≤ w ∧ ∀ i, fits w (cs i)

theorem fits_spec {D : ℝ} {c : CompiledTree t} {e : EvalTree m L D t n}
    (h : c.Matches e) (hd : t.dim ≤ w) : fits w c := by
  induction h with
  | leaf => trivial
  | @split t n a cs x y v u ys _ ih =>
    exact ⟨hd,fun i => ih i ((Nat.le_add_right _ _).trans ((a.shape i).2.1.trans hd))⟩

theorem mergedTree_spec (w : ℕ) (hl : 1 ≤ L) {c : CompiledTree t} (h : buildTree m L n t = some c) (hd : fits w c) :
    ∃ a, mergedTree w m L n t = some ⟨c,a⟩ ∧ a ≤ assembly L c * recordPrice w := by
  induction n generalizing t with
  | zero =>
    rw [buildTree] at h
    cases h
    exact ⟨0,rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [buildTree] at h
    obtain ⟨s,hs,hc⟩ := Option.bind_eq_some_iff.mp h
    unfold collectChildren at hc
    split at hc
    case isFalse => contradiction
    rename_i ok
    cases hc
    rw [fits] at hd
    obtain ⟨hd,hy⟩ := hd
    obtain ⟨a,ha,ba⟩ := node_spec w hl hd hs
    let ys := fun j => (if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)).get (ok j)
    let f := fun j => if s.stop j then some (⟨CompiledTree.leaf (s.children j),0⟩ : Counted _)
        else mergedTree w m L n (s.children j)
    have hh (j : s.labels.carrier) :
        ∃ b, f j = some ⟨ys j,b⟩ ∧ b ≤ assembly L (ys j)*recordPrice w := by
      have he : some (ys j) = _ := Option.some_get (ok j)
      unfold f
      have hw : fits w (ys j) := hy j
      generalize ys j = y at he hw ⊢
      dsimp only at he
      split at he <;> rename_i hj
      · cases he
        exact ⟨0,if_pos hj,Nat.zero_le _⟩
      · rw [if_neg hj]
        exact ih he.symm hw
    choose b eb hb using hh
    have he := ((VisitIndex.localIndex s.visit).cache_eq f).trans (funext eb)
    rw [mergedTree,ha]
    simp only [bind,Option.bind]
    erw [he,finish,dif_pos ((VisitIndex.complete_iff _ _).mpr (fun _ => rfl))]
    refine ⟨_,rfl,?_⟩
    rw [assembly,add_mul]
    apply Nat.add_le_add ba
    change (s.visit.items.map b).sum ≤ (s.visit.items.map fun j => assembly L (ys j)).sum*recordPrice w
    rw [← rowSum s.visit.unique,← rowSum s.visit.unique,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hb i

theorem link_cost {I J K W V : Type} (a : Pass I J W) (b : Pass J K V) :
    cost a.layers ≤ cost (a.link b).layers ∧ cost b.layers ≤ cost (a.link b).layers := by
  simp only [cost,Pass.link,List.flatten_append,List.length_append,CNOT.embedLayers_depth,
    CNOT.embedLayers_gateCount]
  constructor <;> omega

theorem assembly_le (c : CompiledTree t) (L B n : ℕ) (hb : 1 ≤ B) :
    assembly L c ≤ (classAccess L+48)*c.passWork L B n := by
  induction c generalizing n with
  | leaf => exact Nat.zero_le _
  | split s cs ih =>
    let k := fun i => if s.stop i then 0 else n-1
    have hh (xs : List s.labels.carrier) :
        (xs.map fun i => assembly L (cs i)).sum ≤
        (classAccess L+48)*(xs.map fun i => (cs i).passWork L B (k i)).sum := by
      induction xs with
      | nil => simp
      | cons i xs h =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
        exact Nat.add_le_add (ih i (k i)) h
    let a := (CompiledTree.split s cs).cachedPrepare L n
    let b := (CompiledTree.split s cs).cachedReturn L n
    have ha : cost s.prepare ≤ cost a.2.layers := by
      unfold a
      rw [CompiledTree.cachedPrepare]
      exact (link_cost (Pass.start s.prepare) (parallelPrepare s.visit
        ((VisitIndex.localIndex s.visit).cache fun i => (cs i).cachedPrepare L (k i))
        (downDepth L (n-1))).2).1
    have hc : cost s.restore ≤ cost b.2.layers := by
      unfold b
      rw [CompiledTree.cachedReturn]
      exact (link_cost (parallelReturn s.visit
        ((VisitIndex.localIndex s.visit).cache fun i => (cs i).cachedReturn L (k i))
        ((n-1)*combineDepth L)).2 (Pass.start s.restore)).2
    have h₁ := step_cost a.2.layers (show 1 ≤ downDepth L B by
      unfold downDepth; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    have h₂ := step_cost b.2.layers (show 1 ≤ B*combineDepth L by
      unfold combineDepth; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [assembly,CompiledTree.passWork.eq_def]
    dsimp only
    rw [mul_add (classAccess L+48)]
    refine Nat.add_le_add ?_ (hh _)
    change nodeBudget L s ≤ (classAccess L+48)*
      (layerReads (downDepth L B) a.2.layers.length +
      layerReads (B*combineDepth L) b.2.layers.length +
      3*(a.2.layers.flatten.length+b.2.layers.flatten.length))
    unfold nodeBudget
    unfold quota at h₁ h₂
    rw [add_mul]
    apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (by unfold layerReads; omega))
    omega

end QLDPCEncoding.AdditiveFFT.LayerStream
