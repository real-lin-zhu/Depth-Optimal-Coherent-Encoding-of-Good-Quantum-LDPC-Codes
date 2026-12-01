import QLDPCEncoding.XorTreeDecomposition

/-!
# Weighted separators in a rooted tree

The ancestor order has a least root and each path to the root is a
chain. Removing the deepest heavy subtree charges one deleted node
to at least `s+1` units of weight, with no repeated charge.
-/

namespace QLDPCEncoding

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [PartialOrder T] [OrderBot T]

private def ancestorHeight (v : T) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => u ≤ v).card

private theorem ancestorHeight_strictMono : StrictMono (ancestorHeight (T := T)) := by
  classical
  intro u v huv
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans huv.le⟩
  · intro h
    have hv : v ∈ (Finset.univ.filter fun x : T => x ≤ v) := by simp
    have hv' : v ∈ (Finset.univ.filter fun x : T => x ≤ u) := h.symm ▸ hv
    exact huv.not_ge (Finset.mem_filter.mp hv').2

variable (chain : ∀ v a b : T, a ≤ v → b ≤ v → a ≤ b ∨ b ≤ a)
include chain

private theorem exists_first_ancestor_above {u v : T} (huv : u < v) :
    ∃ b : T, u < b ∧ b ≤ v ∧ ∀ z, u < z → z ≤ v → b ≤ z := by
  classical
  let candidates := Finset.univ.filter fun t => u < t ∧ t ≤ v
  have hv : v ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, le_rfl⟩
  obtain ⟨b, hb, hm⟩ := candidates.exists_min_image ancestorHeight ⟨v, hv⟩
  obtain ⟨_, hbu, hbv⟩ := Finset.mem_filter.mp hb
  refine ⟨b, hbu, hbv, ?_⟩
  intro z hzu hzv
  by_contra hn
  have hlt : z < b := lt_of_le_of_ne ((chain v b z hbv hzv).resolve_left hn) (fun h => hn h.ge)
  have hh := ancestorHeight_strictMono hlt
  exact hh.not_ge (hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hzv⟩))

private def firstAncestorAbove (u v : T) : T := by
  classical
  exact if h : u < v then Classical.choose (exists_first_ancestor_above chain h) else u

private theorem firstAncestorAbove_spec {u v : T} (h : u < v) :
    u < firstAncestorAbove chain u v ∧ firstAncestorAbove chain u v ≤ v ∧
      ∀ z, u < z → z ≤ v → firstAncestorAbove chain u v ≤ z := by
  unfold firstAncestorAbove
  rw [dif_pos h]
  exact Classical.choose_spec (exists_first_ancestor_above chain h)

private theorem firstAncestorAbove_eq {u x y : T} (hx : u < x) (hxy : x ≤ y) :
    firstAncestorAbove chain u x = firstAncestorAbove chain u y := by
  obtain ⟨hxa, hax, hminx⟩ := firstAncestorAbove_spec chain hx
  obtain ⟨hyb, _, hminy⟩ := firstAncestorAbove_spec chain (hx.trans_le hxy)
  have hba := hminy _ hxa (hax.trans hxy)
  exact le_antisymm (hminx _ hyb (hba.trans hax)) hba

private def descendantMass (active : Finset T) (weight : T → ℕ) (u : T) : ℕ := by
  classical
  exact ∑ t ∈ active.filter (fun t => u ≤ t), weight t

private theorem exists_partition_of_active_tree (tree : SimpleGraph T)
    (edges : ∀ x y, tree.Adj x y →
      (x < y ∧ ∀ z, x < z → ¬z < y) ∨ (y < x ∧ ∀ z, y < z → ¬z < x))
    (weight : T → ℕ) (s : ℕ) (active : Finset T) (down : ∀ x ∈ active, ∀ y ≤ x, y ∈ active) :
    ∃ (deleted : Finset T) (piece : T → T), deleted ⊆ active ∧
      deleted.card * (s + 1) ≤ ∑ t ∈ active, weight t ∧
      (∀ x ∈ active, x ∉ deleted → piece x ∈ active) ∧
      (∀ x ∈ active, ∀ y ∈ active, x ∉ deleted → y ∉ deleted → tree.Adj x y → piece x = piece y) ∧
      ∀ q : T, (∑ t ∈ active.filter (fun t => t ∉ deleted ∧ piece t = q), weight t) ≤ s := by
  classical
  induction active using Finset.strongInductionOn with
  | _ active ih =>
    by_cases hlight : (∑ t ∈ active, weight t) ≤ s
    · refine ⟨∅, fun _ => ⊥, Finset.empty_subset _, by simp, ?_, fun _ _ _ _ _ _ _ => rfl, ?_⟩
      · intro x hx _
        exact down x hx ⊥ bot_le
      · intro q
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hlight
    have ha : active.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hlight
      simp at hlight
    let heavy := active.filter fun u => s < descendantMass active weight u
    have hroot : ⊥ ∈ heavy := by
      refine Finset.mem_filter.mpr ⟨down ha.choose ha.choose_spec ⊥ bot_le, ?_⟩
      simpa [descendantMass] using lt_of_not_ge hlight
    obtain ⟨b, hb, hmax⟩ := heavy.exists_max_image ancestorHeight ⟨⊥, hroot⟩
    have hbA : b ∈ active := (Finset.mem_filter.mp hb).1
    have hbmass : s < descendantMass active weight b := (Finset.mem_filter.mp hb).2
    have hsmall (u : T) (hu : u ∈ active) (hbu : b < u) : descendantMass active weight u ≤ s := by
      by_contra! h
      exact (ancestorHeight_strictMono hbu).not_ge (hmax u (Finset.mem_filter.mpr ⟨hu, h⟩))
    let below := active.filter fun x => b ≤ x
    let rest := active \ below
    have hbBelow : b ∈ below := Finset.mem_filter.mpr ⟨hbA, le_rfl⟩
    have hbRest : b ∉ rest := fun h => (Finset.mem_sdiff.mp h).2 hbBelow
    have hrest : rest ⊂ active := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h => hbRest (h.symm ▸ hbA)⟩
    have hdown (x : T) (hx : x ∈ rest) (y : T) (hy : y ≤ x) : y ∈ rest := by
      obtain ⟨hxA, hxb⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨down x hxA y hy, fun h => hxb (Finset.mem_filter.mpr
        ⟨hxA, ((Finset.mem_filter.mp h).2).trans hy⟩)⟩
    obtain ⟨removed, old, hsub, hbudget, hplace, hedge, hmass⟩ := ih rest hrest hdown
    let deleted := insert b removed
    let piece (x : T) := if x ∈ below then firstAncestorAbove chain b x else old x
    have hnBR : b ∉ removed := fun h => hbRest (hsub h)
    have hnew (x : T) (hx : x ∈ below) (hxd : x ∉ deleted) : b < x :=
      lt_of_le_of_ne (Finset.mem_filter.mp hx).2 (fun h => hxd (Finset.mem_insert.mpr (Or.inl h.symm)))
    have hbelow (x : T) (hx : x ∈ below) (hxd : x ∉ deleted) : piece x ∈ below ∧ b < piece x ∧ piece x ≤ x := by
      obtain ⟨hbq, hqx, _⟩ := firstAncestorAbove_spec chain (hnew x hx hxd)
      simp only [piece, if_pos hx]
      exact ⟨Finset.mem_filter.mpr ⟨down x (Finset.mem_filter.mp hx).1 _ hqx, hbq.le⟩, hbq, hqx⟩
    have hout (x : T) (hx : x ∈ active) (hxb : x ∉ below) (hxd : x ∉ deleted) :
        x ∈ rest ∧ piece x ∈ rest ∧ piece x = old x := by
      have hxr : x ∈ rest := Finset.mem_sdiff.mpr ⟨hx, hxb⟩
      have hxr' : x ∉ removed := fun h => hxd (Finset.mem_insert_of_mem h)
      refine ⟨hxr, ?_, ?_⟩
      · simpa only [piece, if_neg hxb] using hplace x hxr hxr'
      · simp only [piece, if_neg hxb]
    refine ⟨deleted, piece, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hbA (hsub.trans Finset.sdiff_subset)
    · calc
        _ = removed.card * (s + 1) + (s + 1) := by dsimp only [deleted]; rw [Finset.card_insert_of_notMem hnBR]; ring
        _ ≤ (∑ t ∈ rest, weight t) + (∑ t ∈ below, weight t) := Nat.add_le_add hbudget (Nat.succ_le_of_lt hbmass)
        _ = _ := Finset.sum_sdiff (Finset.filter_subset _ _)
    · intro x hx hxd
      by_cases hxb : x ∈ below
      · exact (Finset.mem_filter.mp (hbelow x hxb hxd).1).1
      · exact (Finset.mem_sdiff.mp (hout x hx hxb hxd).2.1).1
    · intro x hx y hy hxd hyd hxy
      have noCross (x y : T) (hx : x ∈ below) (hy : y ∈ active) (hxd : x ∉ deleted) (hyb : y ∉ below)
          (hadj : tree.Adj x y) : False := by
        have hbx := hnew x hx hxd
        have hny : ¬b ≤ y := fun h => hyb (Finset.mem_filter.mpr ⟨hy, h⟩)
        rcases edges x y hadj with ab | ba
        · exact hny (hbx.le.trans ab.1.le)
        · have hyb' : y < b := lt_of_le_of_ne ((chain x b y hbx.le ba.1.le).resolve_left hny) (fun h => hny h.ge)
          exact ba.2 b hyb' hbx
      by_cases hxb : x ∈ below <;> by_cases hyb : y ∈ below
      · simp only [piece, if_pos hxb, if_pos hyb]
        rcases edges x y hxy with ab | ba
        · exact firstAncestorAbove_eq chain (hnew x hxb hxd) ab.1.le
        · exact (firstAncestorAbove_eq chain (hnew y hyb hyd) ba.1.le).symm
      · exact (noCross x y hxb hy hxd hyb hxy).elim
      · exact (noCross y x hyb hx hyd hxb hxy.symm).elim
      · obtain ⟨hxr, _, hpx⟩ := hout x hx hxb hxd
        obtain ⟨hyr, _, hpy⟩ := hout y hy hyb hyd
        rw [hpx, hpy]
        exact hedge x hxr y hyr (fun h => hxd (Finset.mem_insert_of_mem h)) (fun h => hyd (Finset.mem_insert_of_mem h)) hxy
    · intro q
      let chosen := active.filter fun t => t ∉ deleted ∧ piece t = q
      have inPiece (t : T) (ht : t ∈ chosen) : t ∈ active ∧ t ∉ deleted ∧ piece t = q := Finset.mem_filter.mp ht
      change (∑ t ∈ chosen, weight t) ≤ s
      by_cases hqb : q ∈ below
      · by_cases hn : chosen.Nonempty
        · obtain ⟨x, hx⟩ := hn
          obtain ⟨hxA, hxd, hxq⟩ := inPiece x hx
          have hxb : x ∈ below := by
            by_contra h
            exact (Finset.mem_sdiff.mp (hxq ▸ (hout x hxA h hxd).2.1)).2 hqb
          have hbq : b < q := hxq ▸ (hbelow x hxb hxd).2.1
          apply le_trans _ (hsmall q (Finset.mem_filter.mp hqb).1 hbq)
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
          intro t ht
          obtain ⟨hta, htd, htq⟩ := inPiece t ht
          have htb : t ∈ below := by
            by_contra h
            exact (Finset.mem_sdiff.mp (htq ▸ (hout t hta h htd).2.1)).2 hqb
          exact Finset.mem_filter.mpr ⟨hta, htq ▸ (hbelow t htb htd).2.2⟩
        · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
      · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans (hmass q)
        intro t ht
        obtain ⟨hta, htd, htq⟩ := inPiece t ht
        have htb : t ∉ below := fun h => hqb (htq ▸ (hbelow t h htd).1)
        obtain ⟨htr, _, hpt⟩ := hout t hta htb htd
        exact Finset.mem_filter.mpr ⟨htr, fun h => htd (Finset.mem_insert_of_mem h), hpt.symm.trans htq⟩

/-- The deleted nodes cost at most one per `s+1` units of total weight.
Every surviving edge stays in a piece of weight at most `s`. -/
theorem exists_weighted_tree_separator (tree : SimpleGraph T)
    (edges : ∀ x y, tree.Adj x y →
      (x < y ∧ ∀ z, x < z → ¬z < y) ∨ (y < x ∧ ∀ z, y < z → ¬z < x))
    (weight : T → ℕ) (s : ℕ) :
    ∃ (deleted : Finset T) (piece : T → T),
      deleted.card * (s + 1) ≤ ∑ t, weight t ∧
      (∀ x y, x ∉ deleted → y ∉ deleted → tree.Adj x y → piece x = piece y) ∧
      ∀ q : T, (∑ t ∈ Finset.univ.filter (fun t => t ∉ deleted ∧ piece t = q), weight t) ≤ s := by
  classical
  obtain ⟨deleted, piece, _, hbudget, _, hedge, hmass⟩ :=
    exists_partition_of_active_tree chain tree edges weight s Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨deleted, piece, hbudget, fun x y => hedge x (Finset.mem_univ _) y (Finset.mem_univ _), hmass⟩

end

end QLDPCEncoding
