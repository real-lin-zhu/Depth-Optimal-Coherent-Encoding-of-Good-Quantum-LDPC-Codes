import QLDPCEncoding.LogarithmicPeriod
import QLDPCEncoding.NativeEncodingCircuit

/-!
# Logarithmic native encoding from the elementary kernel

The exact Hadamard and CNOT circuit has a resource coefficient depending
only on the local degree and row count. The elementary-kernel index
provides its logarithmic period.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype A] [Nonempty A]
  [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]

/-- The gate coefficient for the logarithmic-period native encoder. -/
def logarithmicNativeGateCoefficient (degree rows : ℕ) : ℕ :=
  1 + 2 * (degree ^ 2 + 4 * (2 + 4 * rows) * (rows * rows * degree) +
    2 * (rows * (degree - rows) * degree) + 2 * rows)

/-- The depth coefficient for the logarithmic-period native encoder. -/
def logarithmicNativeDepthCoefficient (degree rows : ℕ) : ℕ :=
  1 + (2 * degree ^ 2 + 16 * (2 + 4 * rows) * (rows * rows * degree) +
    8 * (rows * (degree - rows) * degree + 1))

/-- An exact on-block encoder into the literal native CSS code with
the stated logarithmic resource bounds. -/
def HasLogarithmicNativeEncoder (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) : Prop :=
    let n := Fintype.card (Face A A G)
    let degree := Fintype.card A
    let rows := Fintype.card C
    ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
        (layers : List (List (CNOT (Face A A G)))),
      CNOT.ValidLayers layers ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) =
        (degree - 2 * rows) ^ 2 * Fintype.card G ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      Nat.card (systematicXSites P Q) + layers.flatten.length ≤
        logarithmicNativeGateCoefficient degree rows * n * (1 + Nat.log 2 n) ∧
      1 + layers.length ≤ logarithmicNativeDepthCoefficient degree rows * (1 + Nat.log 2 n)

/-- A logarithmic-index elementary kernel supplies the period and all
resources for the exact circuit. -/
theorem exists_logarithmic_nativeEncoder (L R : PairedLabels A G) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (hG : IsPGroup 2 G)
    (K : Subgroup G) (hK : ∀ e : K, e ^ 2 = 1) (hIndex : Nat.card (G ⧸ K) ≤ Nat.log 2 (Nat.card G))
    (hH : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hJ : Function.Surjective (augmentedEndpointStack R J).mulVec) :
    HasLogarithmicNativeEncoder L R H J KA KB := by
  classical
  unfold HasLogarithmicNativeEncoder
  let n := Fintype.card (Face A A G)
  let degree := Fintype.card A
  let rows := Fintype.card C
  let g := Fintype.card G
  let s := 1 + Nat.log 2 n
  let m := 2 + 4 * rows
  let cU := rows * rows * degree
  let cV := rows * (degree - rows) * degree
  have hn : n = degree ^ 2 * g := by simp only [n, degree, g, Fintype.card_prod, pow_two, Nat.mul_assoc]
  have hdegree : 0 < degree := Fintype.card_pos
  have hs : 0 < s := by dsimp only [s]; omega
  have hgn : g ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left g (Nat.pow_pos hdegree : 0 < degree ^ 2)
  have hblock : degree * g ≤ n := by
    rw [hn, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hdegree)
  obtain ⟨j, hj, hT⟩ := exists_logarithmic_inversePeriod K hK hIndex rows
  have hperiod : 2 ^ j ≤ m * s := by
    have hlog : Nat.log 2 g ≤ Nat.log 2 n := Nat.log_mono_right hgn
    have hls : Nat.log 2 g ≤ s := hlog.trans (by dsimp only [s]; omega)
    calc
      _ ≤ 2 + 4 * rows * Nat.log 2 g := by simpa only [Nat.card_eq_fintype_card] using hT
      _ ≤ 2 * s + 4 * rows * s := Nat.add_le_add (Nat.le_mul_of_pos_right _ hs)
        (Nat.mul_le_mul_left _ hls)
      _ = _ := by simp only [m]; ring
  obtain ⟨P, Q, layers, hvalid, hfree, hImage, hgates, hdepth⟩ :=
    exists_nativeHadamardCNOTEncoder L R H J KA KB hG hH hJ j hj
  let T := 2 ^ j
  have hscaled (a b : ℕ) : a + b * T ≤ (a + b * m) * s := by
    calc
      _ ≤ a * s + b * (m * s) := Nat.add_le_add (Nat.le_mul_of_pos_right _ hs) (Nat.mul_le_mul_left _ hperiod)
      _ = _ := by ring
  refine ⟨P, Q, layers, hvalid, hfree, hImage, ?_, ?_⟩
  · let localCost := degree ^ 2 + 4 * m * cU + 2 * cV + 2 * rows
    have hlocal : degree ^ 2 + 4 * T * cU + 2 * cV + 2 * rows ≤ localCost * s := by
      have h := hscaled (degree ^ 2 + 2 * cV + 2 * rows) (4 * cU)
      dsimp only [localCost]
      convert h using 1 <;> ring
    have hblock' : 2 * degree * g ≤ 2 * n := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hblock
    calc
      _ ≤ n + 2 * degree * g * (degree ^ 2 + 4 * T * cU + 2 * cV + 2 * rows) := by
        rw [hn]
        exact hgates
      _ ≤ n * s + (2 * n) * (localCost * s) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hs) (Nat.mul_le_mul hblock' hlocal)
      _ = _ := by
        change _ = logarithmicNativeGateCoefficient degree rows * n * s
        rw [logarithmicNativeGateCoefficient]
        simp only [localCost, m, cU, cV]
        ring
  · have h := hscaled (1 + 2 * degree ^ 2 + 8 * (cV + 1)) (16 * cU)
    refine hdepth.trans ?_
    change 1 + (2 * degree ^ 2 + 16 * T * cU + 8 * (cV + 1)) ≤
      logarithmicNativeDepthCoefficient degree rows * s
    rw [logarithmicNativeDepthCoefficient]
    change _ ≤ (1 + (2 * degree ^ 2 + 16 * m * cU + 8 * (cV + 1))) * s
    convert h using 1 <;> ring

end

end QLDPCEncoding
