import QLDPCEncoding.CongruenceAugmentation
import QLDPCEncoding.NativeEncodingCircuit

/-!
# The congruence baseline circuit

The exact augmentation length gives a permitted common period for
both native pivots. The block length grows as the seed order at
fixed local degree, while the period grows as its indicated root.
-/

namespace QLDPCEncoding.CongruenceSeed

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

theorem congruence_order_scale (N t : ℕ) :
    ((2 : ℕ) ^ t) ^ ((N + 1) ^ 2 - 1) = Nat.card (Group (Fin (N + 1)) t) := by
  rw [card_group_fin_succ, ← pow_mul, Nat.mul_comm t]

/-- Both normalized pivots can use a dyadic period bounded by
`2 (N² - 1) 2^t` for matrix size `N`. -/
theorem exists_congruence_inversePeriod (N t r : ℕ) (hN : 0 < N) :
    ∃ j : ℕ, inversePeriodBound (Group (Fin (N + 1)) t) r (2 ^ j) ∧
      2 ^ j ≤ 2 * ((N + 1) ^ 2 - 1) * 2 ^ t := by
  let b := (N + 1) ^ 2 - 1
  let ell := 1 + b * (2 ^ t - 1)
  let j := (Nat.log 2 ell).succ
  have hpow : 2 ≤ (N + 1) ^ 2 := (by decide : 2 ≤ 4).trans (Nat.pow_le_pow_left (by omega : 2 ≤ N + 1) 2)
  have hb : 1 ≤ b := by dsimp only [b]; omega
  have hs : 0 < (2 : ℕ) ^ t := by positivity
  have hpos : 0 < ell := by dsimp only [ell]; omega
  have ht : ell ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by decide) ell).le
  refine ⟨j, Or.inl ⟨ell, congruence_augmentation_pow_eq_bot N t, ht⟩, ?_⟩
  have hlen : ell ≤ b * 2 ^ t := calc
    _ ≤ b + b * (2 ^ t - 1) := Nat.add_le_add_right hb _
    _ = b * (1 + (2 ^ t - 1)) := by ring
    _ = _ := by rw [show 1 + ((2 : ℕ) ^ t - 1) = 2 ^ t by omega]
  calc
    2 ^ j = 2 * 2 ^ Nat.log 2 ell := by rw [pow_succ']
    _ ≤ 2 * ell := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hpos.ne')
    _ ≤ 2 * (b * 2 ^ t) := Nat.mul_le_mul_left _ hlen
    _ = _ := by rw [mul_assoc]

private theorem affine_period_scaled (c a T M s : ℕ) (hs : 0 < s) (hT : T ≤ M * s) :
    c + a * T ≤ (c + a * M) * s := calc
  _ ≤ c * s + a * (M * s) := Nat.add_le_add (Nat.le_mul_of_pos_right _ hs) (Nat.mul_le_mul_left _ hT)
  _ = _ := by ring

noncomputable section

variable {A C E F : Type} [Fintype A] [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]

/-- For both literal rank tests, the congruence baseline has an exact
on-block Hadamard and CNOT encoder. The factors in its resource bounds
are independent of the congruence level except for the seed order
and `2^t`. -/
theorem exists_congruence_nativeEncoder {N t : ℕ}
    [Fintype (Group (Fin (N + 1)) t)] [DecidableEq (Group (Fin (N + 1)) t)]
    (hN : 0 < N) (L R : PairedLabels A (Group (Fin (N + 1)) t)) (H J : Matrix C A Bit)
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (hL : Function.Surjective (augmentedEndpointStack L H).mulVec)
    (hR : Function.Surjective (augmentedEndpointStack R J).mulVec) :
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card (Group (Fin (N + 1)) t)
    let M := 2 * ((N + 1) ^ 2 - 1)
    let cU := r * r * Δ
    let cV := r * (Δ - r) * Δ
    ∃ (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
        (layers : List (List (CNOT (Face A A (Group (Fin (N + 1)) t))))),
      CNOT.ValidLayers layers ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      Nat.card (systematicXSites P Q) + layers.flatten.length ≤
        (Δ ^ 2 + 2 * Δ * (Δ ^ 2 + 4 * M * cU + 2 * cV + 2 * r)) * g * 2 ^ t ∧
      1 + layers.length ≤ (1 + (2 * Δ ^ 2 + 16 * M * cU + 8 * (cV + 1))) * 2 ^ t := by
  classical
  let Δ := Fintype.card A
  let r := Fintype.card C
  let g := Fintype.card (Group (Fin (N + 1)) t)
  let M := 2 * ((N + 1) ^ 2 - 1)
  let s := (2 : ℕ) ^ t
  let cU := r * r * Δ
  let cV := r * (Δ - r) * Δ
  obtain ⟨j, hj, hT⟩ := exists_congruence_inversePeriod N t r hN
  obtain ⟨P, Q, layers, hv, hk, he, hg, hd⟩ :=
    exists_nativeHadamardCNOTEncoder L R H J KA KB (isPGroup_fin_succ N t) hL hR j hj
  refine ⟨P, Q, layers, hv, hk, he, ?_, ?_⟩
  · change _ ≤ (Δ ^ 2 + 2 * Δ * (Δ ^ 2 + 4 * M * cU + 2 * cV + 2 * r)) * g * s
    have hscaled : Δ ^ 2 + 4 * 2 ^ j * cU + 2 * cV + 2 * r ≤
        (Δ ^ 2 + 4 * M * cU + 2 * cV + 2 * r) * s := by
      have hb := affine_period_scaled (Δ ^ 2 + 2 * cV + 2 * r) (4 * cU) (2 ^ j) M s (by positivity) hT
      convert hb using 1 <;> ring
    calc
      _ ≤ Δ ^ 2 * g + 2 * Δ * g * (Δ ^ 2 + 4 * 2 ^ j * cU + 2 * cV + 2 * r) := hg
      _ ≤ Δ ^ 2 * g * s + 2 * Δ * g * ((Δ ^ 2 + 4 * M * cU + 2 * cV + 2 * r) * s) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ hscaled)
      _ = _ := by ring
  · change _ ≤ (1 + (2 * Δ ^ 2 + 16 * M * cU + 8 * (cV + 1))) * s
    have hscaled : 1 + (2 * Δ ^ 2 + 16 * 2 ^ j * cU + 8 * (cV + 1)) ≤
        (1 + (2 * Δ ^ 2 + 16 * M * cU + 8 * (cV + 1))) * s := by
      have hb := affine_period_scaled (1 + 2 * Δ ^ 2 + 8 * (cV + 1)) (16 * cU) (2 ^ j) M s (by positivity) hT
      convert hb using 1 <;> ring
    exact hd.trans hscaled

end

end QLDPCEncoding.CongruenceSeed
