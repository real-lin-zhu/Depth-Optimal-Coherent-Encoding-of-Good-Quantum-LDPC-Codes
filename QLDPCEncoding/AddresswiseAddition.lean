import QLDPCEncoding.CNOTTranspose
import QLDPCEncoding.RegularLineProjection
import QLDPCEncoding.TranslationTerms

/-!
# CNOT additions for local maps at every address

A rectangular binary matrix adds into a separate target register. Each
nonzero label coefficient gives one layer executed at all group addresses.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

namespace GatePlacement

variable {I J W : Type} [DecidableEq W] [DecidableEq J] (place : GatePlacement I J W)

def emitLayers (layers : SparseLayers I J) : List (List (CNOT W)) := layers.map place.emit

theorem emitLayers_valid (layers : SparseLayers I J) : CNOT.ValidLayers (place.emitLayers layers) := by
  intro layer h
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp h
  exact List.Pairwise.imp_of_mem (fun ha hb hne => place.emitted_gates_disjoint m ha hb hne) (place.emit_nodup m)

@[simp] theorem emitLayers_length (layers : SparseLayers I J) : (place.emitLayers layers).length = layers.length := by
  simp [emitLayers]

@[simp] theorem emitLayers_size (layers : SparseLayers I J) :
    (place.emitLayers layers).flatten.length = layers.gateCount := by
  induction layers with
  | nil => rfl
  | cons m ms ih =>
    change (place.emit m ++ (place.emitLayers ms).flatten).length = m.edges.card + SparseLayers.gateCount ms
    rw [List.length_append, length_emit, ih]

theorem run_emitLayers_off (layers : SparseLayers I J) (x : Bits W) (w : W) (h : ∀ j, place.target j ≠ w) :
    CNOT.run (place.emitLayers layers).flatten x w = x w := by
  induction layers generalizing x with
  | nil => rfl
  | cons m ms ih =>
    change CNOT.run (place.emit m ++ (place.emitLayers ms).flatten) x w = x w
    rw [CNOT.run_append, ih, run_emit_off_target _ _ _ _ h]

theorem run_emitLayers_target (layers : SparseLayers I J) (x : Bits W) (j : J) :
    CNOT.run (place.emitLayers layers).flatten x (place.target j) =
      x (place.target j) + layers.linear (x ∘ place.control) j := by
  induction layers generalizing x with
  | nil => simp [emitLayers, CNOT.run, SparseLayers.linear]
  | cons m ms ih =>
    change CNOT.run (place.emit m ++ (place.emitLayers ms).flatten) x (place.target j) = _
    have hc : CNOT.run (place.emit m) x ∘ place.control = x ∘ place.control := by
      funext i
      exact place.run_emit_off_target m x (place.control i) (fun j => (place.separate i j).symm)
    rw [CNOT.run_append, ih, hc, run_emit_target]
    simp only [SparseLayers.linear, LinearMap.add_apply, Pi.add_apply, add_assoc]

end GatePlacement

section LocalMatrix

variable {I J G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def localTerms (T : Bits I →ₗ[Bit] Bits J) : List (TranslationTerm I J G) :=
  translationTerms (T.toMatrix'.map (algebraMap Bit (MonoidAlgebra Bit G)))

private theorem localTerms_length_le (T : Bits I →ₗ[Bit] Bits J) :
    (localTerms (G := G) T).length ≤ Fintype.card J * Fintype.card I := by
  have hT := length_translationTerms_le (T.toMatrix'.map (algebraMap Bit (MonoidAlgebra Bit G))) {1} (by
    intro j i g h
    simp only [Finset.mem_singleton] at h
    change (MonoidAlgebra.single (1 : G) (T.toMatrix' j i)).coeff g = 0
    simp [Finsupp.single_apply, Ne.symm h])
  simpa only [localTerms, Finset.card_singleton, Nat.mul_one] using hT

private theorem localTerms_linear (T : Bits I →ₗ[Bit] Bits J) :
    (translationLayers (localTerms (G := G) T)).linear = atAddresses T := by
  rw [localTerms, translationLayers_regularLine, sum_translationTerms_matrix,
    regularLine_local, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']

private def addresswisePlacement (view : Equiv.Perm (J × G)) :
    GatePlacement (I × G) (J × G) ((I × G) ⊕ (J × G)) where
  control := ⟨Sum.inl, Sum.inl_injective⟩
  target := view.toEmbedding.trans ⟨Sum.inr, Sum.inr_injective⟩
  separate := fun _ _ => Sum.inl_ne_inr

/-- The target view determines which physical site receives each coefficient. -/
def addresswiseAddition (T : Bits I →ₗ[Bit] Bits J) (view : Equiv.Perm (J × G)) :
    List (List (CNOT ((I × G) ⊕ (J × G)))) :=
  (addresswisePlacement view).emitLayers (translationLayers (localTerms T))

theorem run_addresswiseAddition (T : Bits I →ₗ[Bit] Bits J) (view : Equiv.Perm (J × G))
    (x : Line I G) (y : Line J G) :
    CNOT.run (addresswiseAddition T view).flatten (Sum.elim x y) =
      Sum.elim x (y + (LinearEquiv.funCongrLeft Bit Bit view).symm (atAddresses T x)) := by
  funext q
  cases q with
  | inl i =>
    apply GatePlacement.run_emitLayers_off
    intro j
    exact Sum.inr_ne_inl
  | inr q =>
    obtain ⟨j, rfl⟩ := view.surjective q
    change CNOT.run ((addresswisePlacement (I := I) view).emitLayers (translationLayers (localTerms T))).flatten
      (Sum.elim x y) ((addresswisePlacement (I := I) view).target j) = _
    rw [GatePlacement.run_emitLayers_target, localTerms_linear]
    change y (view j) + atAddresses T x j = y (view j) + atAddresses T x (view.symm (view j))
    rw [view.symm_apply_apply]

theorem addresswiseAddition_resources (T : Bits I →ₗ[Bit] Bits J) (view : Equiv.Perm (J × G)) :
    CNOT.ValidLayers (addresswiseAddition T view) ∧
      (addresswiseAddition T view).flatten.length ≤ Fintype.card J * Fintype.card I * Fintype.card G ∧
      (addresswiseAddition T view).length ≤ Fintype.card J * Fintype.card I := by
  refine ⟨GatePlacement.emitLayers_valid _ _, ?_, ?_⟩
  · rw [addresswiseAddition, GatePlacement.emitLayers_size, translationLayers_gateCount]
    exact Nat.mul_le_mul_right _ (localTerms_length_le T)
  · rw [addresswiseAddition, GatePlacement.emitLayers_length, translationLayers_length]
    exact localTerms_length_le T

end LocalMatrix

end

end QLDPCEncoding
