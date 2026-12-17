import QLDPCEncoding.TableProgram

/-! Concurrent execution on disjoint tables of different dimensions.
Shorter circuits idle after their last layer. -/
namespace QLDPCEncoding.TableProgram
noncomputable section

variable {K : Type} {W : K → Type}
  (P : ∀ k, TableProgram (W k))

def slot (k : K) : W k ↪ Σ i, W i :=
  ⟨Sigma.mk k,fun _ _ h => by simpa using h⟩

def layerAt (k : K) (n : ℕ) : List (CNOT (W k)) :=
  if h : n < (P k).layers.length then (P k).layers[n] else []

def merge (ks : List K) (n : ℕ) : List (CNOT (Σ i, W i)) :=
  ks.flatMap fun k => (layerAt P k n).map (CNOT.embed (slot k))

theorem mergeValid (ks : List K) (hk : ks.Nodup) (n : ℕ) :
    (merge P ks n).Pairwise CNOT.Disjoint := by
  rw [merge,List.pairwise_flatMap]
  constructor
  · intro k _
    apply List.Pairwise.map
    · exact fun _ _ h => CNOT.embed_disjoint (slot k) h
    · unfold layerAt
      split
      · exact (P k).valid _ (List.getElem_mem _)
      · simp
  · refine List.Pairwise.imp ?_ hk
    intro i j h a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨fun e => h (congrArg Sigma.fst e),fun e => h (congrArg Sigma.fst e),
      fun e => h (congrArg Sigma.fst e),fun e => h (congrArg Sigma.fst e)⟩

theorem extend (k : K) (n : ℕ) :
    ((P k).layers.take (n+1)).flatten =
      ((P k).layers.take n).flatten ++ layerAt P k n := by
  unfold layerAt
  split
  · rename_i h
    rw [List.take_succ_eq_append_getElem h,List.flatten_append,List.flatten_singleton]
  · rename_i h
    rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega),List.append_nil]

variable [Fintype K]

section
variable (ks : List K) (hn : ks.Nodup) (ha : ∀ k, k ∈ ks)

omit [Fintype K] in
def inOrder (hn : ks.Nodup) (n : ℕ) : TableProgram (Σ i, W i) where
  layers := (List.range n).map (merge P ks)
  valid l h := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact mergeValid P _ hn i

omit [Fintype K] in
theorem inOrderDepth (n : ℕ) : (inOrder P ks hn n).depth = n := by
  simp [inOrder,depth]

include ha in
theorem inOrderGates (n : ℕ) (h : ∀ k, (P k).depth ≤ n) :
    (inOrder P ks hn n).gates = ∑ k, (P k).gates := by
  have aux (m : ℕ) : (inOrder P ks hn m).gates =
      ∑ k, ((P k).layers.take m).flatten.length := by
    induction m with
    | zero => simp [inOrder,gates]
    | succ m ih =>
      have hc : (merge P ks m).length =
          ∑ k, (layerAt P k m).length := by
        have hp : ks.Perm (Finset.univ : Finset K).toList :=
          (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr (by simp [ha])
        rw [show (merge P ks m).length = (merge P Finset.univ.toList m).length from
          (hp.flatMap_right _).length_eq]
        simp [merge,List.length_flatMap]
      have he : (inOrder P ks hn (m+1)).layers =
          (inOrder P ks hn m).layers ++ [merge P ks m] := by
        simp [inOrder,List.range_succ]
      rw [gates,he,List.flatten_append,List.flatten_singleton,List.length_append,hc]
      rw [gates] at ih
      rw [ih,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [extend,List.length_append]
  rw [aux]
  exact Finset.sum_congr rfl fun k _ => by rw [List.take_of_length_le (h k)]; rfl

variable [DecidableEq K] [∀ i, DecidableEq (W i)]

omit [Fintype K] in
theorem mergeRun (ks : List K) (hk : ks.Nodup) (n : ℕ)
    (v : Bits (Σ i, W i)) (k : K) :
    CNOT.run (merge P ks n) v ∘ slot k =
      if k ∈ ks then CNOT.run (layerAt P k n) (v ∘ slot k) else v ∘ slot k := by
  induction ks generalizing v with
  | nil => simp [merge,CNOT.run]
  | cons j js ih =>
    change CNOT.run ((layerAt P j n).map (CNOT.embed (slot j)) ++ merge P js n) v ∘ slot k = _
    rw [CNOT.run_append,ih (List.nodup_cons.mp hk).2]
    by_cases h : k = j
    · subst j
      simp [(List.nodup_cons.mp hk).1,CNOT.run_embed]
    · have he : CNOT.run ((layerAt P j n).map (CNOT.embed (slot j))) v ∘ slot k =
          v ∘ slot k := by
        funext w
        exact CNOT.run_embed_off _ _ _ _ (by
          rintro ⟨u,hu⟩
          exact h (congrArg Sigma.fst hu).symm)
      simp [he,h]

omit [Fintype K] in
include ha in
theorem inOrderRun (n : ℕ) (h : ∀ i, (P i).depth ≤ n)
    (v : Bits (Σ i, W i)) (k : K) :
    (inOrder P ks hn n).run v ∘ slot k = (P k).run (v ∘ slot k) := by
  have aux (m : ℕ) : (inOrder P ks hn m).run v ∘ slot k =
      CNOT.run ((P k).layers.take m).flatten (v ∘ slot k) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have he : (inOrder P ks hn (m+1)).layers =
          (inOrder P ks hn m).layers ++ [merge P ks m] := by
        simp [inOrder,List.range_succ]
      rw [run,he,List.flatten_append,List.flatten_singleton,CNOT.run_append,
        mergeRun P _ hn,if_pos (ha k),extend,CNOT.run_append]
      rw [run] at ih
      rw [ih]
  rw [aux,List.take_of_length_le (h k)]
  rfl


end

end
end QLDPCEncoding.TableProgram

namespace QLDPCEncoding.CleanAddition
noncomputable section
variable {K : Type} {X Y V : K → Type}

def tableLayout :
    (Σ k, AdditionWires (X k) (Y k) (V k)) ≃
      AdditionWires (Σ k, X k) (Σ k, Y k) (Σ k, V k) where
  toFun p := Sum.elim (fun i => .inl ⟨p.1,i⟩)
    (Sum.elim (fun j => .inr (.inl ⟨p.1,j⟩)) (fun w => .inr (.inr ⟨p.1,w⟩))) p.2
  invFun := Sum.elim (fun i => ⟨i.1,.inl i.2⟩)
    (Sum.elim (fun j => ⟨j.1,.inr (.inl j.2)⟩) (fun w => ⟨w.1,.inr (.inr w.2)⟩))
  left_inv := by rintro ⟨k,i|j|w⟩ <;> rfl
  right_inv := by rintro (i|j|w) <;> rfl

def blockMap (T : ∀ k, Bits (X k) →ₗ[Bit] Bits (Y k)) :
    Bits (Σ k, X k) →ₗ[Bit] Bits (Σ k, Y k) where
  toFun x t := T t.1 (fun i => x ⟨t.1,i⟩) t.2
  map_add' x y := by
    funext t
    exact congrFun ((T t.1).map_add (fun i => x ⟨t.1,i⟩) (fun i => y ⟨t.1,i⟩)) t.2
  map_smul' a x := by
    funext t
    exact congrFun ((T t.1).map_smul a (fun i => x ⟨t.1,i⟩)) t.2

variable [Fintype K] [DecidableEq K] [∀ k, DecidableEq (X k)]
  [∀ k, DecidableEq (Y k)] [∀ k, DecidableEq (V k)]
  {T : ∀ k, Bits (X k) →ₗ[Bit] Bits (Y k)}

/-- Independent coefficient maps or row combines use the largest depth
and the sum of the actual gate counts, including zero-width groups. -/
theorem orderedTables (ks : List K) (hn : ks.Nodup) (ha : ∀ k, k ∈ ks)
    (A : ∀ k, CleanAddition (T k) (V k))
    (n : ℕ) (h : ∀ k, (A k).layers.length ≤ n) :
    ∃ B : CleanAddition (blockMap T) (Σ k, V k),
      B.layers = ((TableProgram.inOrder (fun k => TableProgram.stage (A k)) ks hn n).place
        (tableLayout (X := X) (Y := Y) (V := V)).toEmbedding).layers ∧
      B.layers.length = n ∧ B.layers.flatten.length = ∑ k, (A k).layers.flatten.length := by
  let P := fun k => TableProgram.stage (A k)
  let C := TableProgram.inOrder P ks hn n
  let e := tableLayout (X := X) (Y := Y) (V := V)
  let D := C.place e.toEmbedding
  have hr (x : Bits (Σ k, X k)) (y : Bits (Σ k, Y k)) :
      D.run (additionWord x y 0) = additionWord x (y + blockMap T x) 0 := by
    let v := additionWord x y (0 : Bits (Σ k, V k))
    have he := TableProgram.placeRun e.toEmbedding C v
    funext w
    obtain ⟨⟨k,p⟩,rfl⟩ := e.surjective w
    have hk := TableProgram.inOrderRun P ks hn ha n h (v ∘ e.toEmbedding) k
    have hv : (v ∘ e.toEmbedding) ∘ TableProgram.slot k =
        additionWord (fun i => x ⟨k,i⟩) (fun j => y ⟨k,j⟩) (0 : Bits (V k)) := by
      funext t; rcases t with i|j|u <;> rfl
    rw [hv,show (P k).run _ = _ from (A k).run _ _] at hk
    have ht := (congrFun he ⟨k,p⟩).trans (congrFun hk p)
    rcases p with i|j|u <;> exact ht
  refine ⟨⟨D.layers,D.valid,hr⟩,rfl,?_,?_⟩
  · exact (TableProgram.placeDepth _ _).trans (TableProgram.inOrderDepth P ks hn n)
  · exact (TableProgram.placeGates _ _).trans (TableProgram.inOrderGates P ks hn ha n h)

theorem parallelTables (A : ∀ k, CleanAddition (T k) (V k))
    (n : ℕ) (h : ∀ k, (A k).layers.length ≤ n) :
    ∃ B : CleanAddition (blockMap T) (Σ k, V k),
      B.layers.length = n ∧ B.layers.flatten.length = ∑ k, (A k).layers.flatten.length := by
  obtain ⟨B,_,hb⟩ := orderedTables _ (Finset.univ : Finset K).nodup_toList (by simp) A n h
  exact ⟨B,hb⟩

end
end QLDPCEncoding.CleanAddition
