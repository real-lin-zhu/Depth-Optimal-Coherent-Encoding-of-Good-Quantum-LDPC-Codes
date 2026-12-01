import QLDPCEncoding.NativeTensorChecks
import QLDPCEncoding.SliceDistance

/-!
# Distance of the native labelled Tanner code

The corner restrictions of a logical word give an initial line assignment.
Minimization within its stabilizer coset makes the assignment locally minimal,
so the incidence estimate bounds the weight of the original logical word.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.QuantumTanner QEC.Coding.StabilizerCode

noncomputable section

variable {A B G : Type} [Group G] [DecidableEq G] [Fintype A] [Fintype B] [Fintype G]
  (L : PairedLabels A G) (R : PairedLabels B G)

section MinimumLines

variable [Nonempty A] [Nonempty B]

/-- Construct the nonempty minimum-line witness from a word outside the
given stabilizer space and the two local tensor properties. -/
theorem exists_minimumLineWitness_of_restrictions (side : Bool) (w : Bits (Face A B G))
    {CA : LinearCode Bit A} {CB : LinearCode Bit B} {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hw : w ∉ S)
    (hpatch : ∀ v, vertexColor v = side → restrictCorner L R v w ∈ (dualTensorCode CA CB).carrier)
    (hst : ∀ v, vertexColor v ≠ side → ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ S) :
    Nonempty (MinimumLineWitness ρ (Fintype.card A) lam (Fintype.card G) (HammingWeight w)) := by
  classical
  have ha : 0 < ρ * (Fintype.card A : ℝ) := mul_pos hρ (by exact_mod_cast Fintype.card_pos)
  obtain ⟨h₀, hcodes, hword, hpar, hcost⟩ := LineWords.exists_initial L R side w ha he hpatch
  have hinit : h₀.RepresentsCoset L R CA CB S side w := by
    refine ⟨hcodes, hpar, ?_⟩
    rw [hword, binary_add_self]
    exact S.zero_mem
  obtain ⟨h, hcoset, hmin, hsize⟩ := LineWords.exists_locallyMinimal_coset L R h₀ hinit hst
  have hactive : h.activeEdges.Nonempty := by
    by_contra hn
    have hleft (e : LeftEdge A G) : h.left e = 0 := by
      by_contra he
      exact hn ⟨.inl e, (h.mem_activeEdges _).mpr he⟩
    have hright (e : RightEdge B G) : h.right e = 0 := by
      by_contra he
      exact hn ⟨.inr e, (h.mem_activeEdges _).mpr he⟩
    have hz : h.wordOnColor L R side = 0 := by
      funext p
      simp [LineWords.wordOnColor, LineWords.leftValue, LineWords.rightValue, hleft, hright]
    exact hw (by simpa only [hz, zero_add] using hcoset.2.2)
  have hsizeReal : (h.activeEdges.card : ℝ) ≤ h₀.activeEdges.card := by exact_mod_cast hsize
  exact ⟨h.minimumLineWitness L R (HammingWeight w) hcoset.1 hmin he hcoset.2.1 hΔ hρ hlam
    hL hR hactive (hsizeReal.trans hcost)⟩

end MinimumLines

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B]
  (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

/-- Product expansion of both local pairs bounds the semantic distance of
the literal native code whenever both logical minima exist. -/
theorem native_distance_of_product_expansion [Nonempty A] [Nonempty B]
    {ρ lam : ℝ} (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)
      (ρ * Fintype.card A))
    (heDual : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)
      (ρ * Fintype.card A))
    {dX dZ : ℕ} (hX : CSSXLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dX)
    (hZ : CSSZLogicalMinimumDistance (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) dZ) :
    ∃ d : ℕ, SemanticStabilizerDistance
        (binaryCSSSourceValidStabilizerOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)) d ∧
      relativeDistanceBound ρ (Fintype.card A) lam * Fintype.card (Face A B G) ≤ d := by
  classical
  let CA := parityCheckRowCode H.mulVecLin
  let CB := parityCheckKernelCode J.mulVecLin
  let SX := parityCheckRowCode (nativeXChecks L R H J KB)
  let SZ := parityCheckRowCode (nativeZChecks L R H J KA)
  have hCA : CA.dual = parityCheckKernelCode H.mulVecLin := parityCheckRowCode_dual_eq_kernelCode _
  have hCB : CB.dual = parityCheckRowCode J.mulVecLin := by
    change (parityCheckKernelCode J.mulVecLin).dual = _
    rw [← parityCheckRowCode_dual_eq_kernelCode, LinearCode.dual_dual_eq]
  have hstabX (v : Vertex G) (hv : vertexColor v = false) :
      ∀ z ∈ (tensorCode CA CB).carrier, extendCorner L R v z ∈ SX.carrier :=
    fun _ hz => extendCorner_mem_nativeXRows L R H J KB v hv hz
  have hstabZ (v : Vertex G) (hv : vertexColor v = true) :
      ∀ z ∈ (tensorCode CA.dual CB.dual).carrier, extendCorner L R v z ∈ SZ.carrier := by
    rw [hCA, hCB]
    exact fun _ hz => extendCorner_mem_nativeZRows L R H J KA v hv hz
  obtain ⟨x, hx, houtX, hweightX, _⟩ := id hX
  obtain ⟨z, hz, houtZ, hweightZ, _⟩ := id hZ
  have hxDual : x ∈ SZ.dual.carrier := by
    simpa only [SZ, parityCheckRowCode_dual_eq_kernelCode] using hx
  have hzDual : z ∈ SX.dual.carrier := by
    simpa only [SX, parityCheckRowCode_dual_eq_kernelCode] using hz
  have hpatchX (v : Vertex G) (hv : vertexColor v = true) :
      restrictCorner L R v x ∈ (dualTensorCode CA CB).carrier := by
    simpa only [LinearCode.dual_dual_eq] using restrictCorner_mem_dualTensor L R hxDual (hstabZ v hv)
  have hpatchZ (v : Vertex G) (hv : vertexColor v = false) :
      restrictCorner L R v z ∈ (dualTensorCode CA.dual CB.dual).carrier :=
    restrictCorner_mem_dualTensor L R hzDual (hstabX v hv)
  have heDual' : HasProductExpansion CA.dual CB.dual (ρ * Fintype.card A) := by
    rw [hCA, hCB]
    exact heDual
  have hxWitness : Nonempty (MinimumLineWitness ρ (Fintype.card A) lam (Fintype.card G) dX) := by
    rw [← hweightX]
    apply exists_minimumLineWitness_of_restrictions L R true x hΔ hρ hlam hL hR he houtX hpatchX
    intro v hv
    exact hstabX v (Bool.eq_false_of_not_eq_true hv)
  have hzWitness : Nonempty (MinimumLineWitness ρ (Fintype.card A) lam (Fintype.card G) dZ) := by
    rw [← hweightZ]
    apply exists_minimumLineWitness_of_restrictions L R false z hΔ hρ hlam hL hR heDual' houtZ hpatchZ
    intro v hv
    exact hstabZ v (Bool.eq_true_of_not_eq_false hv)
  obtain ⟨wX⟩ := hxWitness
  obtain ⟨wZ⟩ := hzWitness
  have hΔpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hgpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hn : (Fintype.card (Face A B G) : ℝ) = (Fintype.card A : ℝ) ^ 2 * Fintype.card G := by
    simp only [Face, Fintype.card_prod, hΔ, Nat.cast_mul, pow_two, mul_assoc]
  exact css_distance_of_minimum_lines _ _ (nativeChecks_orthogonal L R H J KA KB)
    hρ hΔpos hgpos hn hX hZ wX wZ

/-- The distance conclusion of labelled compatibility, with logical
minima obtained from the augmented rank tests and the strict rate bounds. -/
theorem native_compatibility_distance {ρ lam : ℝ}
    (hG : IsPGroup 2 G) (hΔ : Fintype.card B = Fintype.card A)
    (hA : 2 * Fintype.card C < Fintype.card A) (hB : 2 * Fintype.card D < Fintype.card B)
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack R J).mulVec)
    (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hgap : lam < ρ ^ 2 / (ρ + 4))
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)
      (ρ * Fintype.card A))
    (heDual : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)
      (ρ * Fintype.card A)) :
    0 < relativeDistanceBound ρ (Fintype.card A) lam ∧
      ∃ d : ℕ, SemanticStabilizerDistance
          (binaryCSSSourceValidStabilizerOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
            (nativeChecks_orthogonal L R H J KA KB)) d ∧
        relativeDistanceBound ρ (Fintype.card A) lam ≤ (d : ℝ) / Fintype.card (Face A B G) := by
  classical
  let : Nonempty A := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hA)
  let : Nonempty B := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hB)
  obtain ⟨N⟩ := exists_nativeNormalization L R H J hG hH hJ
  obtain ⟨dX, dZ, hX, hZ⟩ := N.exists_sector_minimumDistances KA KB hA hB
  obtain ⟨d, hd, hdn⟩ := native_distance_of_product_expansion L R H J KA KB hΔ hρ hlam hL hR he heDual hX hZ
  have hmargin : 0 < spectralMargin ρ lam := by
    have h := (lt_div_iff₀ (by positivity : 0 < ρ + 4)).mp hgap
    unfold spectralMargin
    rw [mul_comm]
    exact sub_pos.mpr h
  refine ⟨?_, d, hd, (le_div_iff₀ ?_).mpr hdn⟩
  · unfold relativeDistanceBound quadraticCoefficient
    positivity
  · exact_mod_cast Fintype.card_pos

end

end QLDPCEncoding.Tanner
