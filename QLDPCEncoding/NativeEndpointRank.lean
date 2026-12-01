import QLDPCEncoding.LabelledFaces
import QLDPCEncoding.RegularLine

/-!
# Rank of the labelled endpoint maps

Reading the coefficients of a group-algebra word gives the labelled
address representation. Address inversion converts a right translation
into a left translation by the inverse element.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

variable {G A C : Type*} [Group G] [Finite G] [Fintype A] [Fintype C]

/-- The two local matrices, stacked, before lifting address translations. -/
def augmentedEndpointStack (L : PairedLabels A G) (F : Matrix C A Bit) :
    Matrix (Bool × C) A Bit :=
  Matrix.of fun p a => if p.1 then F p.2 (L.inverse a) else F p.2 a

/-- The stacked left endpoints before expanding the regular coefficients. -/
def leftGroupStack (L : PairedLabels A G) (F : Matrix C A Bit) :
    Matrix (Bool × C) A (MonoidAlgebra Bit G) :=
  Matrix.of fun p a =>
    if p.1 then MonoidAlgebra.single (L.generator a) (F p.2 (L.inverse a))
      else MonoidAlgebra.single 1 (F p.2 a)

theorem leftGroupStack_augmentation (L : PairedLabels A G) (F : Matrix C A Bit) :
    (leftGroupStack L F).map (augmentation (E := G)) = augmentedEndpointStack L F := by
  apply Matrix.ext
  rintro ⟨h, c⟩ a
  cases h <;> simp [leftGroupStack, augmentedEndpointStack, augmentation,
    MonoidAlgebra.lift_single]

private def stackLeft (L : PairedLabels A G) (F : Matrix C A Bit) :
    Line A G → Line (Bool × C) G :=
  fun x p => L.leftEndpoint F p.1.1 x (p.1.2, p.2)

private theorem translate_stack (L : PairedLabels A G) (F : Matrix C A Bit)
    (x : A → MonoidAlgebra Bit G) :
    stackLeft L F (lineOfCoefficients x) = lineOfCoefficients ((leftGroupStack L F).mulVec x) := by
  funext ⟨⟨h, c⟩, g⟩
  change L.leftEndpoint F h (lineOfCoefficients x) (c, g) =
    (∑ a, leftGroupStack L F (h, c) a * x a).coeff g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  cases h
  · change (∑ a, F c a * (x a).coeff g) = _
    simp [leftGroupStack]
  · rw [PairedLabels.leftEndpoint_shifted_apply]
    simp [leftGroupStack]

theorem regularLine_leftGroupStack_apply (L : PairedLabels A G) (F : Matrix C A Bit)
    (x : Line A G) (h : Bool) (c : C) (g : G) :
    regularLine (leftGroupStack L F) x ((h, c), g) = L.leftEndpoint F h x (c, g) := by
  have he := congrFun (translate_stack L F (lineOfCoefficients.symm x)) ((h, c), g)
  rw [LinearEquiv.apply_symm_apply] at he
  exact he.symm

/-- The actual pair of left endpoints is onto exactly when the stacked
binary augmentation is onto. -/
theorem leftEndpoint_rank_iff [DecidableEq C] (hG : IsPGroup 2 G)
    (L : PairedLabels A G) (F : Matrix C A Bit) :
    Function.Surjective (fun x : Line A G => fun h => L.leftEndpoint F h x) ↔
      Function.Surjective (augmentedEndpointStack L F).mulVec := by
  rw [← leftGroupStack_augmentation, ← endpoint_rank_iff_augmentation hG]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (fun b p => lineOfCoefficients y ((b, p.1), p.2))
    refine ⟨lineOfCoefficients.symm x, lineOfCoefficients.injective ?_⟩
    rw [← translate_stack, LinearEquiv.apply_symm_apply]
    funext ⟨⟨b, c⟩, g⟩
    exact congrFun (congrFun hx b) (c, g)
  · intro h y
    obtain ⟨x, hx⟩ := h (lineOfCoefficients.symm (fun p => y p.1.1 (p.1.2, p.2)))
    refine ⟨lineOfCoefficients x, ?_⟩
    funext b p
    have he := congrFun (translate_stack L F x) ((b, p.1), p.2)
    rw [hx, LinearEquiv.apply_symm_apply] at he
    exact he

/-- Invert each translating element while retaining the original labels. -/
def PairedLabels.reverseTranslations (L : PairedLabels A G) : PairedLabels A G where
  generator a := (L.generator a)⁻¹
  inverse := L.inverse
  involutive := L.involutive
  different := L.different
  generator_inverse a := by simp [L.generator_inverse]

private def invertAddress {I : Type*} (x : Line I G) : Line I G :=
  fun p => x (p.1, p.2⁻¹)

private theorem invertAddress_involutive {I : Type*} :
    Function.Involutive (invertAddress (I := I) (G := G)) := by
  intro x
  funext p
  simp [invertAddress]

private theorem stack_invert (L : PairedLabels A G) (F : Matrix C A Bit)
    (x : Line A G) (h : Bool) :
    L.rightEndpoint F h (invertAddress x) =
      invertAddress (L.reverseTranslations.leftEndpoint F h x) := by
  funext ⟨c, g⟩
  cases h
  · rfl
  · change L.rightEndpoint F true (invertAddress x) (c, g) =
        L.reverseTranslations.leftEndpoint F true x (c, g⁻¹)
    rw [PairedLabels.rightEndpoint_shifted_apply, PairedLabels.leftEndpoint_shifted_apply]
    simp [invertAddress, PairedLabels.reverseTranslations]

/-- The analogous rank test for right translations, including repeated labels. -/
theorem rightEndpoint_rank_iff [DecidableEq C] (hG : IsPGroup 2 G)
    (L : PairedLabels A G) (F : Matrix C A Bit) :
    Function.Surjective (fun x : Line A G => fun h => L.rightEndpoint F h x) ↔
      Function.Surjective (augmentedEndpointStack L F).mulVec := by
  change _ ↔ Function.Surjective (augmentedEndpointStack L.reverseTranslations F).mulVec
  rw [← leftEndpoint_rank_iff hG]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (fun b => invertAddress (y b))
    refine ⟨invertAddress x, ?_⟩
    funext b
    apply invertAddress_involutive.injective
    rw [← stack_invert, invertAddress_involutive x]
    exact congrFun hx b
  · intro h y
    obtain ⟨x, hx⟩ := h (fun b => invertAddress (y b))
    refine ⟨invertAddress x, ?_⟩
    funext b
    change L.rightEndpoint F b (invertAddress x) = y b
    have he : L.reverseTranslations.leftEndpoint F b x = invertAddress (y b) :=
      congrFun hx b
    rw [stack_invert, he, invertAddress_involutive]

end

end QLDPCEncoding
