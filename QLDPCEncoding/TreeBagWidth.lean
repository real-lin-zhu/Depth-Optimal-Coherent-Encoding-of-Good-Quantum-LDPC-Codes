import QLDPCEncoding.WeightedTreeSeparator

/-!
# Output-weighted separators of finite tree decompositions

Each output contributes one unit of weight to the bag to which its
signal is assigned. The ancestor order comes from the unique paths to
a chosen root of the decomposition tree.
-/

namespace QLDPCEncoding

open SimpleGraph SimpleGraph.Walk
open QEC.Coding

noncomputable section

private theorem suffix_comparable {T : Type} {xs ys zs : List T}
    (hx : xs <:+ zs) (hy : ys <:+ zs) : xs <:+ ys ∨ ys <:+ xs := by
  have compare (a b c : List T) (ha : a <+: c) (hb : b <+: c)
      (hle : a.length ≤ b.length) : a <+: b := by
    apply List.prefix_iff_eq_take.mpr
    calc
      a = c.take a.length := List.prefix_iff_eq_take.mp ha
      _ = (c.take b.length).take a.length := by rw [List.take_take, Nat.min_eq_left hle]
      _ = b.take a.length := congrArg (List.take a.length) (List.prefix_iff_eq_take.mp hb).symm
  have hx' : xs.reverse <+: zs.reverse := by simpa only [List.reverse_prefix] using hx
  have hy' : ys.reverse <+: zs.reverse := by simpa only [List.reverse_prefix] using hy
  rcases le_total xs.reverse.length ys.reverse.length with h | h
  · exact Or.inl (by simpa only [List.reverse_prefix] using compare _ _ _ hx' hy' h)
  · exact Or.inr (by simpa only [List.reverse_prefix] using compare _ _ _ hy' hx' h)

/-- A finite tree admits a weighted separator of at most one vertex per
`s + 1` units of total weight, with at most `s` weight in each piece. -/
theorem isTree_exists_weighted_separator {T : Type} [Fintype T] [DecidableEq T]
    (tree : SimpleGraph T) (htree : tree.IsTree) (weight : T → ℕ) (s : ℕ) :
    ∃ (deleted : Finset T) (piece : T → T),
      deleted.card * (s + 1) ≤ ∑ t, weight t ∧
      (∀ x y, x ∉ deleted → y ∉ deleted → tree.Adj x y → piece x = piece y) ∧
      ∀ q : T, (∑ t ∈ Finset.univ.filter (fun t => t ∉ deleted ∧ piece t = q), weight t) ≤ s := by
  classical
  obtain ⟨root⟩ := htree.connected.nonempty
  choose path hpath unique using (htree.existsUnique_path · root)
  have drop_eq (v u : T) (h : u ∈ (path v).support) : (path v).dropUntil u h = path u :=
    unique u _ ((hpath v).dropUntil h)
  have depth_le {u v : T} (h : u ∈ (path v).support) : (path u).length ≤ (path v).length := by
    rw [← drop_eq v u h]
    exact (path v).length_dropUntil_le_length h
  have depth_lt {u v : T} (h : u ∈ (path v).support) (hne : u ≠ v) : (path u).length < (path v).length := by
    rw [← drop_eq v u h]
    exact length_dropUntil_lt_length h hne
  letI : PartialOrder T :=
    { le := fun u v => u ∈ (path v).support
      le_refl := fun u => (path u).start_mem_support
      le_trans := fun u v w huv hvw => (path w).support_dropUntil_subset_support hvw
        (drop_eq w v hvw ▸ huv)
      le_antisymm := fun u v huv hvu => by
        by_contra h
        exact (depth_lt huv h).not_ge (depth_le hvu) }
  letI : OrderBot T :=
    { bot := root
      bot_le := fun v => (path v).end_mem_support }
  have chain (v a b : T) (ha : a ≤ v) (hb : b ≤ v) : a ≤ b ∨ b ≤ a := by
    have hs (x : T) (h : x ≤ v) : (path x).support <:+ (path v).support := by
      rw [← drop_eq v x h]
      exact (path v).support_dropUntil_suffix_support h
    rcases suffix_comparable (hs a ha) (hs b hb) with h | h
    · exact Or.inl (h.subset (path a).start_mem_support)
    · exact Or.inr (h.subset (path b).start_mem_support)
  have cover (x y : T) (hxy : tree.Adj x y) (hle : (path x).length ≤ (path y).length) :
      x < y ∧ ∀ z, x < z → ¬ z < y := by
    have hy : y ∉ (path x).support := by
      intro hy
      have ht : (path x).takeUntil y hy = .cons hxy .nil := by
        refine (htree.existsUnique_path x y).unique ((hpath x).takeUntil _) ?_
        simp [hxy.ne]
      rw [← take_spec _ hy, length_append, ht, length_cons, length_nil, drop_eq x y hy] at hle
      omega
    have hcons : Walk.cons hxy.symm (path x) = path y :=
      unique y _ ((cons_isPath_iff _ _).mpr ⟨hpath x, hy⟩)
    have hlen : (path y).length = (path x).length + 1 := by rw [← hcons, length_cons]
    have hlt : x < y := by
      refine lt_of_le_of_ne ?_ hxy.ne
      change x ∈ (path y).support
      rw [← hcons, support_cons]
      exact List.mem_cons_of_mem _ (path x).start_mem_support
    refine ⟨hlt, fun z hxz hzy => ?_⟩
    have hx := depth_lt hxz.le hxz.ne
    have hz := depth_lt hzy.le hzy.ne
    omega
  apply exists_weighted_tree_separator chain tree _ weight s
  intro x y hxy
  rcases le_total (path x).length (path y).length with h | h
  · exact Or.inl (cover x y hxy h)
  · exact Or.inr (cover y x hxy.symm h)

namespace XorSignalCircuit

variable {I O V J T : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq O] [DecidableEq V] [DecidableEq J] [DecidableEq T]
    (C : XorSignalCircuit I O V)

/-- A decomposition gives a partition of surviving signals, with an
explicit bound on the deleted signals and the outputs in each piece. -/
theorem exists_decomposition_output_separator (D : GraphTreeDecomposition C.signalGraph T)
    (s w : ℕ) (hw : ∀ t, (D.bag t).card ≤ w + 1) :
    ∃ (removed : Finset V) (assign : V → T),
      (s + 1) * removed.card ≤ (w + 1) * Fintype.card O ∧
      (∀ a b, a ∉ removed → b ∉ removed → C.signalGraph.Adj a b → assign a = assign b) ∧
      ∀ q, C.pieceOutputCount removed assign q ≤ s := by
  classical
  let place (o : O) := D.place (C.output o)
  let weight (t : T) := (Finset.univ.filter fun o : O => place o = t).card
  obtain ⟨deleted, piece, hbudget, hedge, hmass⟩ := isTree_exists_weighted_separator D.tree D.isTree weight s
  let removed := D.deletedSignals deleted
  let assign := piece ∘ D.place
  have htotal : ∑ t, weight t = Fintype.card O := by
    simpa [weight] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ place
  refine ⟨removed, assign, ?_, D.survivingEdge_same_piece deleted piece hedge, ?_⟩
  · calc
      _ ≤ (s + 1) * ((w + 1) * deleted.card) :=
        Nat.mul_le_mul_left _ (D.deletedSignals_card_le deleted w hw)
      _ = (w + 1) * (deleted.card * (s + 1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (hbudget.trans_eq htotal)
  · intro q
    have hm :
        (Finset.univ.filter fun o : O => place o ∉ deleted ∧ piece (place o) = q).card ≤ s := by
      simpa [weight, Finset.sum_card_fiberwise_eq_card_filter] using hmass q
    unfold pieceOutputCount
    refine (Finset.card_le_card ?_).trans hm
    intro o ho
    obtain ⟨hmem, hq⟩ := Finset.mem_filter.mp ho
    have hsurv : C.output o ∉ removed := (Finset.mem_filter.mp hmem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.bag_survives deleted hsurv (D.place_mem _), hq⟩

/-- The sparse-load lower bound applies to every finite signal-graph
tree decomposition, weighted by the number of outputs in each bag. -/
theorem treewidth_finite_bound (W : Bits J →ₗ[Bit] Bits I) (D : GraphTreeDecomposition C.signalGraph T)
    (d s v L w : ℕ) (hL : 0 < L) (hv : v ≤ L) (hw : ∀ t, (D.bag t).card ≤ w + 1)
    (hload : ∀ j, HammingWeight (W (Pi.single j 1)) ≤ v)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (C.outputMap (W z))) :
    (s + 1) * min ((Fintype.card J) ⌈/⌉ (L.choose v)) (d - v * (Fintype.card O / L + s) - 1) ≤
      (w + 1) * Fintype.card O := by
  obtain ⟨removed, assign, hsize, hedge, hweight⟩ := C.exists_decomposition_output_separator D s w hw
  exact (Nat.mul_le_mul_left _ (C.separator_card_lower_bound W removed assign hedge d s v L hL hv hweight hload hd)).trans hsize

end XorSignalCircuit

end

end QLDPCEncoding
