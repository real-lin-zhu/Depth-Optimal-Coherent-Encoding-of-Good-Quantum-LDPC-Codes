import QLDPCEncoding.CayleyOrdinaryExpansion
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Edge expansion of the simple undirected Cayley graph
-/

namespace QLDPCEncoding

noncomputable section

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def leftCayleyGraph (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun x y => y * x⁻¹ ∈ S)

omit [Fintype G] [DecidableEq G] in
theorem leftCayleyGraph_adj (S : Finset G) (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (x y : G) :
    (leftCayleyGraph S).Adj x y ↔ x ≠ y ∧ y * x⁻¹ ∈ S := by
  rw [leftCayleyGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hy | hx⟩
    · exact ⟨hne, hy⟩
    · exact ⟨hne, by simpa only [mul_inv_rev, inv_inv] using hSymm _ hx⟩
  · rintro ⟨hne, hy⟩
    exact ⟨hne, Or.inl hy⟩

/-- Each undirected cut edge is represented once by ordering its
inside endpoint before its outside endpoint. -/
def cayleyEdgeBoundary (S B : Finset G) : Finset (G × G) :=
  (B.product (Finset.univ \ B)).filter (fun p => p.2 * p.1⁻¹ ∈ S)

theorem mem_cayleyEdgeBoundary {S B : Finset G} (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (x y : G) :
    (x, y) ∈ cayleyEdgeBoundary S B ↔ x ∈ B ∧ y ∉ B ∧ (leftCayleyGraph S).Adj x y := by
  constructor
  · intro h
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hOutside⟩ := Finset.mem_product.mp hp
    have hy := (Finset.mem_sdiff.mp hOutside).2
    exact ⟨hx, hy, (leftCayleyGraph_adj S hSymm x y).mpr ⟨fun he => hy (he ▸ hx), hs⟩⟩
  · rintro ⟨hx, hy, hAdj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩, ((leftCayleyGraph_adj S hSymm x y).mp hAdj).2⟩

theorem card_cayleyCrossings_eq_twice_boundary (S B : Finset G) (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) :
    (cayleyCrossings S B).card = 2 * (cayleyEdgeBoundary S B).card := by
  let leaving := (cayleyCrossings S B).filter (fun p => p.2 ∈ B)
  let entering := (cayleyCrossings S B).filter (fun p => p.2 ∉ B)
  have hLeave {s x : G} : (s, x) ∈ leaving ↔ s ∈ S ∧ x ∈ B ∧ s * x ∉ B := by
    simp only [leaving, Finset.mem_filter, mem_cayleyCrossings]
    tauto
  have hEnter {s x : G} : (s, x) ∈ entering ↔ s ∈ S ∧ x ∉ B ∧ s * x ∈ B := by
    simp only [entering, Finset.mem_filter, mem_cayleyCrossings]
    tauto
  have hBoundary : leaving.card = (cayleyEdgeBoundary S B).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1 * p.2))
    · rintro ⟨s, x⟩ hs
      obtain ⟨hS, hx, hy⟩ := hLeave.mp hs
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩,
        by simpa only [mul_inv_cancel_right] using hS⟩
    · rintro ⟨s, x⟩ _ ⟨t, y⟩ _ h
      have he : x = y := congrArg Prod.fst h
      subst y
      exact Prod.ext (mul_right_cancel (congrArg Prod.snd h)) rfl
    · rintro ⟨x, y⟩ hy
      obtain ⟨hPair, hS⟩ := Finset.mem_filter.mp hy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hPair
      have he : (y * x⁻¹) * x = y := inv_mul_cancel_right _ _
      exact ⟨(y * x⁻¹, x), hLeave.mpr ⟨hS, hx, he.symm ▸ (Finset.mem_sdiff.mp hy).2⟩, Prod.ext rfl he⟩
  have hBoth : leaving.card = entering.card := by
    let rev (p : G × G) : G × G := (p.1⁻¹, p.1 * p.2)
    have hRev : Function.Involutive rev := fun ⟨s, x⟩ => by simp [rev]
    apply Finset.card_bijective rev (hRev.bijective)
    rintro ⟨s, x⟩
    change (s, x) ∈ leaving ↔ (s⁻¹, s * x) ∈ entering
    rw [hLeave, hEnter, inv_mul_cancel_left]
    constructor
    · rintro ⟨hS, hx, hy⟩
      exact ⟨hSymm _ hS, hy, hx⟩
    · rintro ⟨hS, hy, hx⟩
      exact ⟨by simpa using hSymm _ hS, hx, hy⟩
  have h := Finset.card_filter_add_card_filter_not (s := cayleyCrossings S B) (p := fun p => p.2 ∈ B)
  change leaving.card + entering.card = _ at h
  omega

def HasCayleyEdgeExpansion (S : Finset G) (ε : ℝ) : Prop :=
  ∀ B : Finset G, 2 * B.card ≤ Fintype.card G → ε * B.card ≤ (cayleyEdgeBoundary S B).card

theorem hasCayleyEdgeExpansion_of_directed (S : Finset G) (hSymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {ε : ℝ} (h : HasCayleyExpansion S ε) : HasCayleyEdgeExpansion S (ε / 2) := by
  intro B hB
  have hBound := h B hB
  rw [card_cayleyCrossings_eq_twice_boundary S B hSymm, Nat.cast_mul, Nat.cast_ofNat] at hBound
  linarith only [hBound]

end

end QLDPCEncoding
