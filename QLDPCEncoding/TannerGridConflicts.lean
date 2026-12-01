import QLDPCEncoding.TannerGauge

/-!
# Intersections of local decoder grids

Each local change is supported on its own labelled faces. A grid can meet
only the other three vertex classes at each of those faces.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)

def gridFaces (v : Vertex G) : Finset (Face A B G) :=
  Finset.univ.image fun p : A × B => faceAt L R v p.1 p.2

theorem mem_gridFaces (v : Vertex G) (p : Face A B G) :
    p ∈ gridFaces L R v ↔ faceVertex L R v.1 v.2.1 p = v := by
  constructor
  · intro hp
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact faceVertex_faceAt L R v a b
  · intro h
    let q := L.corner R v.1 v.2.1 p
    apply Finset.mem_image.mpr
    refine ⟨(q.1, q.2.1), Finset.mem_univ _, ?_⟩
    have he := faceAt_faceVertex L R v.1 v.2.1 p
    rwa [h] at he

theorem card_gridFaces (v : Vertex G) : (gridFaces L R v).card = Fintype.card A * Fintype.card B := by
  have hinj : Function.Injective (fun p : A × B => faceAt L R v p.1 p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have he := (L.corner_involutive R v.1 v.2.1).injective h
    exact congrArg (fun p : Face A B G => (p.1, p.2.1)) he
  rw [gridFaces, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod]

theorem hammingSupport_extendCorner_subset_grid (v : Vertex G) (w : Bits (A × B)) :
    hammingSupport (extendCorner L R v w) ⊆ gridFaces L R v := by
  intro p hp
  have hn : extendCorner L R v w p ≠ 0 := (Finset.mem_filter.mp hp).2
  rcases v with ⟨i, j, g⟩
  apply (mem_gridFaces L R (i, j, g) p).mpr
  have hg : (L.corner R i j p).2.2 = g := by
    by_contra h
    apply hn
    rw [extendCorner_apply]
    exact if_neg h
  simp [faceVertex, hg]

theorem gridFaces_disjoint_of_sameClass {v w : Vertex G}
    (hclass : (v.1, v.2.1) = (w.1, w.2.1)) (hne : v ≠ w) :
    Disjoint (gridFaces L R v) (gridFaces L R w) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hv := (mem_gridFaces L R v p).mp hp
  have hw := (mem_gridFaces L R w p).mp hq
  obtain ⟨hi, hj⟩ := Prod.mk.inj hclass
  rw [hi, hj] at hv
  exact hne (hv.symm.trans hw)

/-- The closed neighborhood for intersections of decoder grids. -/
def gridNeighbors (v : Vertex G) : Finset (Vertex G) :=
  insert v (((gridFaces L R v).product (Finset.univ.erase (v.1, v.2.1))).image
    fun p => faceVertex L R p.2.1 p.2.2 p.1)

theorem mem_gridNeighbors (v w : Vertex G) : w ∈ gridNeighbors L R v ↔
    w = v ∨ (gridFaces L R v ∩ gridFaces L R w).Nonempty := by
  rw [gridNeighbors, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨⟨p, i, j⟩, hp, rfl⟩ := Finset.mem_image.mp h
      refine Or.inr ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hp).1, ?_⟩⟩
      exact (mem_gridFaces L R (faceVertex L R i j p) p).mpr rfl
  · rintro (h | ⟨p, hp⟩)
    · exact Or.inl h
    · rcases Finset.mem_inter.mp hp with ⟨hpv, hpw⟩
      by_cases he : w = v
      · exact Or.inl he
      · have hclass : (w.1, w.2.1) ≠ (v.1, v.2.1) := by
          intro h
          exact Finset.disjoint_left.mp (gridFaces_disjoint_of_sameClass L R h.symm (fun hvw => he hvw.symm)) hpv hpw
        apply Or.inr
        exact Finset.mem_image.mpr ⟨(p, w.1, w.2.1),
          Finset.mem_product.mpr ⟨hpv, Finset.mem_erase.mpr ⟨hclass, Finset.mem_univ _⟩⟩,
          (mem_gridFaces L R w p).mp hpw⟩

theorem card_gridNeighbors_le (v : Vertex G) (hΔ : Fintype.card B = Fintype.card A) :
    (gridNeighbors L R v).card ≤ 1 + 3 * Fintype.card A ^ 2 := by
  classical
  let other := Finset.univ.erase (v.1, v.2.1)
  have hc : other.card = 3 := by
    rw [show other = Finset.univ.erase (v.1, v.2.1) from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  let pairs := (gridFaces L R v).product other
  let neighbor := fun p : Face A B G × (Bool × Bool) => faceVertex L R p.2.1 p.2.2 p.1
  calc
    _ ≤ (pairs.image neighbor).card + 1 := Finset.card_insert_le _ _
    _ ≤ pairs.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = _ := by
      change (gridFaces L R v ×ˢ other).card + 1 = _
      rw [Finset.card_product, card_gridFaces, hc, hΔ]
      ring

end

end QLDPCEncoding.Tanner
