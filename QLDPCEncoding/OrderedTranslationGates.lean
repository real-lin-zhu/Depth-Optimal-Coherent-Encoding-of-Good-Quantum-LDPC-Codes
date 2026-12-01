import QLDPCEncoding.NativeOrderedTerms

/-!
# Listing the gates of translation layers in address order

A translation descriptor fixes its two local wire labels. Each address
contributes one gate. Left and right translations use the same ordered
address list, with the right target using the inverse shift.
-/

namespace QLDPCEncoding.OrderedTranslationGates

open OrderedTranslationTerms

abbrev Edge (I J X : Type) := (J × X) × (I × X)

variable {I J X G : Type} {n j : ℕ}

def edge (mul : X → X → X) (inv : X → X) (right : Bool)
    (term : TranslationTerm I J X) (x : X) : Edge I J X :=
  ((term.destination, if right then mul x (inv term.shift) else mul term.shift x),
    (term.source, x))

def edges (order : Fin n ≃ X) (mul : X → X → X) (inv : X → X) (right : Bool)
    (term : TranslationTerm I J X) : List (Edge I J X) :=
  (enumerate order).map (edge mul inv right term)

def decodeEdge (decode : X → G) (e : Edge I J X) : Edge I J G :=
  ((e.1.1, decode e.1.2), (e.2.1, decode e.2.2))

theorem length_edges (order : Fin n ≃ X) (mul : X → X → X) (inv : X → X) (right : Bool)
    (term : TranslationTerm I J X) : (edges order mul inv right term).length = n := by
  simp [edges, enumerate]

variable [Group G] [Fintype G]

noncomputable def matching (right : Bool) (term : TranslationTerm I J G) :
    Matching (I × G) (J × G) :=
  if right then term.rightMatching else term.matching

private theorem mem_matching (right : Bool) (term : TranslationTerm I J G) (e : Edge I J G) :
    e ∈ (matching right term).edges ↔ ∃ g : G, e = edge (· * ·) Inv.inv right term g := by
  cases right with
  | false =>
    simp only [matching, Bool.false_eq_true, if_false, TranslationTerm.matching,
      Finset.mem_map, Finset.mem_univ, true_and]
    exact exists_congr fun g => eq_comm
  | true =>
    simp only [matching, if_true, TranslationTerm.rightMatching, Matching.relabel,
      TranslationTerm.matching, Finset.map_map, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x⁻¹, ?_⟩
      change ((term.destination, (term.shift * x)⁻¹), (term.source, x⁻¹)) = _
      simp [edge, mul_inv_rev]
    · rintro ⟨x, rfl⟩
      refine ⟨x⁻¹, ?_⟩
      change ((term.destination, (term.shift * x⁻¹)⁻¹), (term.source, (x⁻¹)⁻¹)) = _
      simp [edge, mul_inv_rev]

theorem decoded_edges_perm (order : Fin n ≃ X) (mul : X → X → X) (inv : X → X) (right : Bool)
    (decode : X ≃ G) (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹) (term : TranslationTerm I J X) :
    ((edges order mul inv right term).map (decodeEdge decode)).Perm
      (matching right (decodeTerm decode term)).edges.toList := by
  let f := edge (· * ·) Inv.inv right (decodeTerm decode term)
  have hmap : (edges order mul inv right term).map (decodeEdge decode) =
      ((enumerate order).map decode).map f := by
    simp only [edges, List.map_map]
    congr 1
    funext x
    cases right <;> simp [edge, decodeEdge, decodeTerm, f, hmul, hinv]
  have hnodup : (((enumerate order).map decode).map f).Nodup :=
    ((enumerate_nodup order).map decode.injective).map (fun _ _ h =>
      congrArg (fun e : Edge I J G => e.2.2) h)
  rw [hmap, List.perm_ext_iff_of_nodup hnodup
    (matching right (decodeTerm decode term)).edges.nodup_toList]
  intro e
  rw [List.mem_map, Finset.mem_toList, mem_matching]
  constructor
  · rintro ⟨g, _, h⟩
    exact ⟨g, h.symm⟩
  · rintro ⟨g, h⟩
    refine ⟨g, List.mem_map.mpr ⟨decode.symm g, mem_enumerate order _, decode.apply_symm_apply _⟩, h.symm⟩

def readEdges (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X) : List (Edge J J X) :=
  ((enumerate rowOrder) ×ˢ (enumerate addressOrder)).map fun p => (p, p)

variable [Fintype J]

omit [Group G] in
theorem decoded_readEdges_perm (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X) (decode : X ≃ G) :
    ((readEdges rowOrder addressOrder).map (decodeEdge decode)).Perm
      (Matching.ofEquiv (Equiv.refl (J × G))).edges.toList := by
  let D := (Equiv.refl J).prodCongr decode
  let f (p : J × X) : Edge J J G := (D p, D p)
  have hmap : (readEdges rowOrder addressOrder).map (decodeEdge decode) =
      ((enumerate rowOrder) ×ˢ (enumerate addressOrder)).map f := by
    rw [readEdges, List.map_map]
    rfl
  have hnodup : (((enumerate rowOrder) ×ˢ (enumerate addressOrder)).map f).Nodup :=
    ((enumerate_nodup rowOrder).product (enumerate_nodup addressOrder)).map (fun _ _ h =>
      D.injective (congrArg Prod.fst h))
  rw [hmap, List.perm_ext_iff_of_nodup hnodup (Matching.ofEquiv (Equiv.refl (J × G))).edges.nodup_toList]
  intro e
  rw [List.mem_map, Finset.mem_toList]
  simp only [Matching.ofEquiv, Finset.mem_map, Finset.mem_univ, true_and, Equiv.refl_apply]
  constructor
  · rintro ⟨p, _, h⟩
    exact ⟨D p, h⟩
  · rintro ⟨p, h⟩
    change (p, p) = e at h
    exact ⟨D.symm p, List.mem_product.mpr ⟨mem_enumerate rowOrder _, mem_enumerate addressOrder _⟩,
      by simpa only [f, Equiv.apply_symm_apply] using h⟩

end QLDPCEncoding.OrderedTranslationGates
