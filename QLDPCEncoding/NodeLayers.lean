import QLDPCEncoding.DegreeCache
import QLDPCEncoding.Counted

namespace QLDPCEncoding.AdditiveFFT
open CleanAddition

def mergeClasses {n : ℕ} {T : Fin n → Type} (rows : ∀ i, List (List (CNOT (T i))))
    (depth : ℕ) :=
  (List.range depth).map fun j =>
    (List.finRange n).flatMap fun i =>
      (if h : j < (rows i).length then (rows i)[j] else []).map
        (CNOT.embed (TableProgram.slot i))

/-- Access each cached class once per requested layer. An optional list
lookup stops at the requested slot, even if later layers are very long.
The counter covers the row pointer and list spine, excluding gate embeds. -/
def readClasses {n : ℕ} {T : Fin n → Type} (rows : ∀ i, List (List (CNOT (T i))))
    (depth : ℕ) :=
  Counted.scan (List.range depth) fun j =>
    let r := Counted.scan (List.finRange n) fun i =>
      (⟨((rows i)[j]?.getD []).map (CNOT.embed (TableProgram.slot i)),j+2⟩ : Counted _)
    (⟨r.value.flatten,r.work⟩ : Counted _)

theorem readClasses_spec {n : ℕ} {T : Fin n → Type} (rows : ∀ i, List (List (CNOT (T i))))
    (depth : ℕ) :
    (readClasses rows depth).value = mergeClasses rows depth ∧
      (readClasses rows depth).work ≤ depth*(n*(depth+2)) := by
  constructor
  · simp only [readClasses,Counted.scan_value,mergeClasses]
    apply List.map_congr_left
    intro j _
    apply List.flatMap_congr
    intro i _
    by_cases h : j < (rows i).length
    · rw [List.getElem?_eq_getElem h,dif_pos h]; rfl
    · rw [List.getElem?_eq_none (by omega),dif_neg h]; rfl
  · unfold readClasses
    apply le_trans (Counted.scan_work_le _ _ (n*(depth+2)) ?_)
    · rw [List.length_range]
    intro j hj
    dsimp only
    apply le_trans (Counted.scan_work_le _ _ (depth+2) ?_)
    · rw [List.length_finRange]
    intro i _
    exact Nat.add_le_add_right (List.mem_range.mp hj).le _

variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]

def assembleClasses (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (k L : ℕ) {J : Type} {m : ℕ} (key : J ≃ Σ i, ClassKey m P U k i)
    (C : ∀ i : Degree P k, ClassLayers U (DegreeRow P k i) m (k-i.val)) :
    PairedLayers J (Active (P ⊕ U) k) (Finset (P ⊕ U)) :=
  let layout := tableLayout (X := RowInput P U k)
    (Y := fun i => (C i).inputs) (V := fun i => (C i).temp)
  let e := (inputOrder (P := P) (U := U) k).symm.sumCongr
    ((Equiv.refl (Σ i, (C i).inputs)).sumCongr (Equiv.refl (Σ i, (C i).temp)))
  let pre := readClasses (fun i => (C i).prepare) (12*(10*L+1)+12)
  let first := CNOT.embedLayers e.toEmbedding (CNOT.embedLayers layout.toEmbedding pre.value)
  let raw := readClasses (fun i => (C i).restore) (2*(L*(L+1))+5)
  let back := tableLayout (X := fun i => (C i).outputs)
    (Y := RowOutput P U k) (V := fun i => (C i).scratch)
  let pad := padPlacement (I := Σ i, (C i).outputs) (W := Σ i, (C i).scratch)
    (rowAddress (P := P) (U := U) k)
  let mid := CNOT.embedLayers pad (CNOT.embedLayers back.toEmbedding raw.value)
  let f := outputOnly (I := Σ i, (C i).outputs) (W := Σ i, (C i).scratch)
    (J := Finset U × Finset P)
  let z := peeledRows po vo
  let g := (Equiv.refl (Σ i, (C i).outputs)).sumCongr
    ((tableOrder (P := P) (U := U)).sumCongr (Equiv.refl (Σ i, (C i).scratch)))
  let last := CNOT.embedLayers g.toEmbedding (CNOT.embedLayers f (CNOT.reverseLayers z) ++
    mid ++ CNOT.embedLayers f z)
  let o := (WireOrder.numbered (Equiv.refl (Degree P k)))
  ⟨_,_,_,_,WireOrder.family o (fun i => (C i).temps),
    WireOrder.family o (fun i => (C i).extras),assemblePorts key (fun i => (C i).ports),first,last⟩

def assembleOptions {n : ℕ} {α : Fin n → Type 1} {β : Type 1}
    (cs : ∀ i, Option (α i)) (f : (∀ i, α i) → β) : Option β :=
  if h : ∀ i, (cs i).isSome = true then some (f fun i => (cs i).get (h i)) else none

theorem assembleOptions_eq {n : ℕ} {α : Fin n → Type 1} {β : Type 1}
    (cs : ∀ i, Option (α i)) (f : (∀ i, α i) → β) (ys : ∀ i, α i)
    (h : ∀ i, cs i = some (ys i)) : assembleOptions cs f = some (f ys) := by
  rw [funext h,assembleOptions,dif_pos (by simp)]
  rfl

def nodeLayers (m L d k : ℕ) :=
  let P := Fin (10*L)
  let U := Fin (d-10*L)
  let cs := fun i : Degree P k =>
    classLayers (rowOrders (Equiv.refl P) (Equiv.refl U) i) m (10*L+1) (k-i.val)
  assembleOptions (DegreeCache.cache cs)
    (assembleClasses (cardOrder (Equiv.refl P)) (cardOrder (Equiv.refl U)) k L (m := m)
      (keyLayout m (10*L) (d-10*L) k))

theorem Transition.nodeLayers_spec {t : Task} {m L : ℕ} {D : ℝ} (s : Transition t m L D) :
    ∃ a b, nodeLayers m L t.dim t.cap = some ⟨_,_,_,_,a,b,groupPorts s.groups,
      prepRows (Equiv.refl _) (Equiv.refl _) s.groups,
      returnRows t.cap (cardOrder (Equiv.refl _)) (cardOrder (Equiv.refl _))
        (fun i => (s.groups i).B) (2*(L*(L+1))+5)⟩ := by
  unfold nodeLayers
  dsimp only
  choose a b h using s.classLayers_spec
  rw [DegreeCache.cache_eq,assembleOptions_eq _ _ _ h]
  unfold assembleClasses
  simp only [(readClasses_spec _ _).1]
  exact ⟨_,_,rfl⟩

end QLDPCEncoding.AdditiveFFT
