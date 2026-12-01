import QLDPCEncoding.NativeTranslationBounds
import QLDPCEncoding.PairedLines
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Selecting the two systematic pivots of a native line

The first elimination is local in the label register. After it, the
augmented shifted endpoint remains onto on the complement of the first
pivots. A minor from that complement lifts to the native group algebra.
-/

namespace QLDPCEncoding

noncomputable section

open scoped Matrix

variable {A G J : Type} [Group G] [Fintype G] [Fintype A] [Fintype J]
  [DecidableEq A] [DecidableEq J]

/-- Both selected pivot sets and the local normalization preceding the inverse solve. -/
structure SystematicNativePivot (L : PairedLabels A G) (H : Matrix J A Bit) where
  first : J ↪ A
  second : J ↪ A
  disjoint : ∀ j, second j ∉ Set.range first
  localChange : (Matrix A A Bit)ˣ
  first_eq : ∀ j a, (H * localChange.val) j a = if first j = a then 1 else 0
  fixes_complement : ∀ a ∉ Set.range first, ∀ b, localChange.val a b = (1 : Matrix A A Bit) a b
  pivot : (Matrix J J (MonoidAlgebra Bit G))ˣ
  pivot_eq : pivot.val = normalizedShiftedBlock L H (localChange.val.submatrix id second)

/-- The full augmented rank test supplies the manuscript's two successive
pivot selections and its invertible shifted block. -/
theorem exists_systematicNativePivot (hG : IsPGroup 2 G) (L : PairedLabels A G) (H : Matrix J A Bit)
    (hstack : Function.Surjective (augmentedEndpointStack L H).mulVec) :
    Nonempty (SystematicNativePivot L H) := by
  classical
  have hH : Function.Surjective H.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hstack (fun p => if p.1 then 0 else y p.2)
    exact ⟨x, funext fun j => congrFun hx (false, j)⟩
  let f : MonoidAlgebra Bit G →ₐ[Bit] Bit := augmentation
  let F := H.map (algebraMap Bit (MonoidAlgebra Bit G))
  have hF : F.map f = H := by
    apply Matrix.ext
    intro j a
    exact f.commutes (H j a)
  obtain ⟨p₀, _, ⟨U, rfl⟩, hselect, hfixed⟩ :=
    stacked_pivots_fix_complement hG F (by rwa [hF])
  let C := Units.map f.toRingHom.mapMatrix.toMonoidHom U
  have hC (j : J) (a : A) : (H * C.val) j a = if p₀ j = a then 1 else 0 := by
    have he := congrArg (fun M : Matrix J A (MonoidAlgebra Bit G) => M.map f) hselect
    rw [Matrix.map_mul, hF] at he
    change H * C.val = (pivotProjection (G := G) p₀).map f at he
    rw [he]
    by_cases h : p₀ j = a <;> simp [pivotProjection, h]
  have hfix (a : A) (ha : a ∉ Set.range p₀) (b : A) : C.val a b = (1 : Matrix A A Bit) a b := by
    change f (U.val a b) = _
    rw [hfixed a ha b]
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  let stack := augmentedEndpointStack L H * C.val
  have hstack' : Function.Surjective stack.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hstack y
    refine ⟨(C⁻¹).val.mulVec x, ?_⟩
    rw [Matrix.mulVec_mulVec, show stack = augmentedEndpointStack L H * C.val from rfl,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, hx]
  let picked := (Finset.univ : Finset J).map p₀
  let rest := (Finset.univ : Finset A) \ picked
  let lower : Matrix J rest Bit := stack.submatrix (fun j => (true, j)) Subtype.val
  have hlower : Function.Surjective lower.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hstack' (fun p => if p.1 then y p.2 else 0)
    have hz (j : J) : x (p₀ j) = 0 := by
      have he := congrFun hx (false, j)
      change (∑ a, (H * C.val) j a * x a) = 0 at he
      simpa [hC, ite_mul] using he
    refine ⟨fun a => x a.val, ?_⟩
    funext j
    change (∑ a : rest, stack (true, j) a.val * x a.val) = y j
    rw [← Finset.sum_subtype rest (fun _ => Iff.rfl) (fun a : A => stack (true, j) a * x a)]
    have he := congrFun hx (true, j)
    change (∑ a : A, stack (true, j) a * x a) = y j at he
    rw [← he]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have hp : a ∈ picked := by
      by_contra hn
      exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    rw [hz, mul_zero]
  obtain ⟨p₁', hp₁'⟩ := exists_binary_column_minor lower hlower
  let p₁ : J ↪ A := p₁'.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hd (j : J) : p₁ j ∉ Set.range p₀ := by
    rintro ⟨i, hi⟩
    have hm : p₁ j ∉ picked := (Finset.mem_sdiff.mp (p₁' j).property).2
    exact hm (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
  let M := normalizedShiftedBlock L H (C.val.submatrix id p₁)
  have hM : M.map f = lower.submatrix id p₁' := by
    apply Matrix.ext
    intro i j
    change f (∑ a, leftGroupStack L H (true, i) a *
        algebraMap Bit (MonoidAlgebra Bit G) (C.val a (p₁ j))) =
      ∑ a, augmentedEndpointStack L H (true, i) a * C.val a (p₁ j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    have he := congrFun (congrFun (leftGroupStack_augmentation L H) (true, i)) a
    change f (leftGroupStack L H (true, i) a) = augmentedEndpointStack L H (true, i) a at he
    rw [map_mul, he, f.commutes]
    rfl
  have hu : IsUnit M := (isUnit_iff_isUnit_augmentation hG M).mpr (by
    change IsUnit (M.map f)
    rw [hM]
    exact Matrix.mulVec_surjective_iff_isUnit.mp hp₁')
  obtain ⟨Mp, hMp⟩ := hu
  exact ⟨⟨p₀, p₁, hd, C, hC, hfix, Mp, hMp⟩⟩

namespace SystematicNativePivot

variable {L : PairedLabels A G} {H : Matrix J A Bit} (P : SystematicNativePivot L H)

/-- The input to the shear consists of the first pivots and the free labels. -/
def inputLabels : Finset A := Finset.univ \ Finset.univ.map P.second

theorem inputLabels_card : Fintype.card (↥P.inputLabels) = Fintype.card A - Fintype.card J := by
  rw [Fintype.card_coe P.inputLabels, inputLabels,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map]
  simp only [Finset.card_univ]

include P in
theorem two_pivots_fit : 2 * Fintype.card J ≤ Fintype.card A := by
  let s := (Finset.univ : Finset J).map P.first
  let t := (Finset.univ : Finset J).map P.second
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro a hs ht
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    exact P.disjoint j ⟨i, hi⟩
  have hn := Finset.card_le_univ (s ∪ t)
  rw [Finset.card_union_of_disjoint hd] at hn
  simpa only [s, t, Finset.card_map, Finset.card_univ, two_mul] using hn

/-- Both work banks fit on one partner line in the original block. -/
def borrowBanks : Bool × (J × G) ↪ (↥P.inputLabels × G) ⊕ (J × G) := by
  apply borrowLayout
  have h := P.two_pivots_fit
  have hj : Fintype.card J ≤ Fintype.card A := by omega
  rw [Fintype.card_prod, Fintype.card_prod, P.inputLabels_card, ← add_mul, Nat.sub_add_cancel hj,
    ← mul_assoc]
  exact Nat.mul_le_mul_right (Fintype.card G) h

def loadBlock : Matrix J (↥P.inputLabels) (MonoidAlgebra Bit G) :=
  normalizedShiftedBlock L H (P.localChange.val.submatrix id Subtype.val)

variable [DecidableEq G]

def inverseProgram (T : ℕ) : CNOTProgram (↥P.inputLabels × G) (J × G) :=
  CNOTProgram.translationInverseAdder P.pivot P.loadBlock T

theorem run_inverseProgram (hG : IsPGroup 2 G) (j : ℕ)
    (h : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (x : Line (↥P.inputLabels) G) (y : Line J G) (w : Line J G × Line J G) :
    CNOTProgram.run (P.inverseProgram (2 ^ j)) (x, y, w) =
      (x, y + regularLine (P.pivot⁻¹).val (regularLine P.loadBlock x), w) :=
  CNOTProgram.run_translationInverseAdder P.pivot P.loadBlock hG j h x y w

theorem inverseProgram_resources (T : ℕ) :
    let cU := Fintype.card J * Fintype.card J * Fintype.card A
    let cV := Fintype.card J * (Fintype.card A - Fintype.card J) * Fintype.card A
    (P.inverseProgram T).gateCount ≤ (4 * T * cU + 2 * cV + 2 * Fintype.card J) * Fintype.card G ∧
    (P.inverseProgram T).length ≤ 4 * T * cU + 2 * cV + 2 := by
  simpa only [inverseProgram, loadBlock, P.inputLabels_card] using
    CNOTProgram.translationInverseAdder_resources L H (P.localChange.val.submatrix id P.second)
      (P.localChange.val.submatrix id (fun a : ↥P.inputLabels => a.val)) P.pivot P.pivot_eq T

end SystematicNativePivot

end

end QLDPCEncoding
