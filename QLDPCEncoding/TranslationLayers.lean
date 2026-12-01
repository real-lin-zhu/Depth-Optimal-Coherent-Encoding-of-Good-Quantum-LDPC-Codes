import QLDPCEncoding.RegularLine
import QLDPCEncoding.CompileInverse

/-!
# Compiling sparse translation terms

One translated matrix entry is a matching of one CNOT per address,
between two allocated registers. The resulting layers implement the
regular action of the original list of terms.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

variable {I J G : Type*} [Group G] [Fintype G]

structure TranslationTerm (I J G : Type*) where
  source : I
  destination : J
  shift : G

namespace TranslationTerm

def matching (t : TranslationTerm I J G) : Matching (I × G) (J × G) where
  edges := Finset.univ.map
    ⟨fun x => ((t.destination, t.shift * x), (t.source, x)),
      fun _ _ h => congrArg (fun p : (J × G) × (I × G) => p.2.2) h⟩
  targets := by
    intro a ha b hb h
    rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, _, rfl⟩
    have he : t.shift * x = t.shift * y := congrArg Prod.snd h
    rw [mul_left_cancel he]
  controls := by
    intro a ha b hb h
    rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, _, rfl⟩
    have he : x = y := congrArg Prod.snd h
    rw [he]

@[simp] theorem matching_card (t : TranslationTerm I J G) :
    t.matching.edges.card = Fintype.card G := by simp [matching]

variable [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq G]

def matrix (t : TranslationTerm I J G) : Matrix J I (MonoidAlgebra Bit G) :=
  Matrix.of fun j i =>
    if j = t.destination ∧ i = t.source then MonoidAlgebra.single t.shift 1 else 0

@[simp] theorem matching_apply (t : TranslationTerm I J G) (x : Line I G) (j : J) (g : G) :
    t.matching.linear x (j, g) =
      if j = t.destination then x (t.source, t.shift⁻¹ * g) else 0 := by
  rw [Matching.linear_apply, matching, Finset.sum_map]
  change (∑ a : G, if (t.destination, t.shift * a) = (j, g) then x (t.source, a) else 0) = _
  by_cases h : j = t.destination
  · subst j
    simp only [Prod.mk.injEq, true_and]
    have he (a : G) : t.shift * a = g ↔ a = t.shift⁻¹ * g := eq_inv_mul_iff_mul_eq.symm
    simp_rw [he]
    simp
  · simp [h, Ne.symm h]

theorem matching_regularLine (t : TranslationTerm I J G) :
    t.matching.linear = regularLine t.matrix := by
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  rw [matching_apply]
  change _ = (∑ i, t.matrix j i * lineOfCoefficients.symm x i).coeff g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases h : j = t.destination
  · rw [if_pos h, Finset.sum_eq_single t.source]
    · simp [matrix, h, MonoidAlgebra.coeff_single_mul_apply]
    · intro i _ hi
      simp [matrix, hi]
    · simp
  · simp [matrix, h]

end TranslationTerm

def translationLayers (terms : List (TranslationTerm I J G)) :
    SparseLayers (I × G) (J × G) :=
  terms.map TranslationTerm.matching

theorem translationLayers_gateCount (terms : List (TranslationTerm I J G)) :
    (translationLayers terms).gateCount = terms.length * Fintype.card G := by
  induction terms with
  | nil => simp [translationLayers, SparseLayers.gateCount]
  | cons t terms ih =>
    change t.matching.edges.card + (translationLayers terms).gateCount = _
    rw [TranslationTerm.matching_card, ih, List.length_cons, Nat.succ_mul, add_comm]

theorem translationLayers_length (terms : List (TranslationTerm I J G)) :
    (translationLayers terms).length = terms.length := by simp [translationLayers]

theorem translationLayers_regularLine [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq G]
    (terms : List (TranslationTerm I J G)) :
    (translationLayers terms).linear = regularLine (terms.map TranslationTerm.matrix).sum := by
  induction terms with
  | nil => simp [translationLayers, SparseLayers.linear]
  | cons t terms ih =>
    change t.matching.linear + (translationLayers terms).linear =
      regularLine ((t :: terms).map TranslationTerm.matrix).sum
    rw [List.map_cons, List.sum_cons, regularLine_add, ← t.matching_regularLine, ih]

namespace CNOTProgram

/-- The compiled finite circuit applies the inverse of the group-algebra
pivot to the loaded word, with the short dyadic period and restored work. -/
theorem run_translation_inverseAdder [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq G]
    (E : Subgroup G) (hG : IsPGroup 2 G) (hE : ∀ e : E, e ^ 2 = 1)
    (M N : (Matrix J J (MonoidAlgebra Bit G))ˣ) (W : Matrix J I (MonoidAlgebra Bit G))
    (U : List (TranslationTerm J J G)) (V : List (TranslationTerm I J G))
    (hU : (U.map TranslationTerm.matrix).sum = N.val * M.val)
    (hV : (V.map TranslationTerm.matrix).sum = N.val * W)
    (haug : (N.val * M.val - 1).map (augmentation (E := G)) = 0)
    (j : ℕ) (hj : 2 * (Fintype.card J * Nat.card (G ⧸ E)) ≤ 2 ^ j)
    (x : Line I G) (y : Line J G) (w : Line J G × Line J G) :
    run (inverseAdder (translationLayers U) (translationLayers V) (2 ^ j)) (x, y, w) =
      (x, y + regularLine (M⁻¹).val (regularLine W x), w) := by
  have hp := regularLine_subgroup_period E hG hE (N.val * M.val - 1) haug j hj
  exact run_inverseAdder_exact (regularLineUnit M) (regularLineUnit N) (regularLine W)
    (translationLayers U) (translationLayers V) j
    (by rw [translationLayers_regularLine, hU, regularLine_mul]; rfl)
    (by rw [translationLayers_regularLine, hV, regularLine_mul]; rfl)
    (by rw [translationLayers_regularLine, hU]; simpa only [add_comm (1 : Matrix J J _),
        sub_add_cancel] using hp) x y w

theorem gateCount_translation_inverseAdder [Fintype J] [DecidableEq J] [DecidableEq G]
    (U : List (TranslationTerm J J G)) (V : List (TranslationTerm I J G)) (T : ℕ) :
    gateCount (inverseAdder (translationLayers U) (translationLayers V) T) =
      (4 * T * U.length + 2 * V.length + 2 * Fintype.card J) * Fintype.card G := by
  rw [gateCount_inverseAdder, translationLayers_gateCount, translationLayers_gateCount,
    Fintype.card_prod]
  ring

end CNOTProgram

end

end QLDPCEncoding
