import QLDPCEncoding.NativeIndexedWorklist

/-!
# One-round native recovery with uniform resource bounds

The worklist and the bounded-fan-in circuit act on the same reported
syndrome and obey one joint Pauli error bound. Their resource constants
use only the local parameters and the recovery margin.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.PauliSymplectic

noncomputable section

/-- A common positive coefficient for the two reduced residual bounds. -/
def jointRecoveryCoefficient (rho degree lam : ℝ) : ℝ :=
  let a := rho / 2
  max 1 (max (degree ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam))
    (degree ^ 2 * (1 + 2 * ((4 * rho + 8) * (parallelNoiseFactor a lam + 2)) / spectralMargin rho lam)))

theorem jointRecoveryCoefficient_pos (rho degree lam : ℝ) : 0 < jointRecoveryCoefficient rho degree lam :=
  (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)

variable {A C D E F : Type} [Fintype A] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  (H : Matrix C A Bit) (J : Matrix D A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Both implementations recover the native Pauli coset within the same
joint radius, with worklist, circuit size, and circuit depth bounds. -/
def HasNativeJointRecovery (L : PairedLabels A G) (rho lam : ℝ) (seq size depth : ℕ) : Prop :=
  ∃ (xOrder : List (LocalMove (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (zOrder : List (LocalMove (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
    (xMoves : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
    (zMoves : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin))),
    let P := nativeZChecks L L H J KA
    let Q := nativeXChecks L L H J KB
    let SX := (parityCheckRowCode Q).carrier
    let SZ := (parityCheckRowCode P).carrier
    let n := Fintype.card (Face A A G)
    let c := nativeJointParallelCircuit L L H J KA KB xMoves zMoves rho lam
    c.size ≤ size * n * (Nat.log 2 n + 2) ∧ c.depth ≤ depth * (Nat.log 2 n + 2) ∧
      ∀ reported : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G)),
        let output := c.eval (bitBoolEquiv ∘ reported)
        let sequential := nativeIndexedWorklistPauliCorrection L L H J KA KB xOrder zOrder reported
        let parallel := pauliOfComponents (fun p => bitBoolEquiv.symm (output (.inl p)))
          (fun p => bitBoolEquiv.symm (output (.inr p)))
        nativeIndexedWorklistOperations L L H J KA KB xOrder zOrder reported ≤ seq * n ∧
          ∀ e : Binary (Face A A G),
            let t := HammingWeight (reported + stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) e)
            let tau := jointRecoveryRadius rho (Fintype.card A) lam
            let k := jointRecoveryCoefficient rho (Fintype.card A) lam
            (cssReducedWeight SX SZ e : ℝ) + t ≤ tau * n →
            (cssReducedWeight SX SZ (binaryMul e sequential) : ℝ) ≤ k * t ∧
            (cssReducedWeight SX SZ (binaryMul e parallel) : ℝ) ≤ k * t

set_option maxHeartbeats 800000 in
/-- At fixed local data the same three resource constants work for
every finite seed group and every native block meeting the tests. -/
theorem exists_uniform_nativeJointRecovery [Nonempty A] {rho lam : ℝ}
    (hρ : 0 < rho) (hlam : 0 ≤ lam) (hγ : 0 < spectralMargin (rho / 2) lam)
    (he : HasProductExpansion (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin) (rho * Fintype.card A))
    (heDual : HasProductExpansion (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin) (rho * Fintype.card A)) :
    ∃ seq size depth : ℕ,
      ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] (L : PairedLabels A G),
        IsPGroup 2 G → Function.Surjective (augmentedEndpointStack L H).mulVec →
        Function.Surjective (augmentedEndpointStack L J).mulVec →
        WalkNormBound (leftSteps L) lam → WalkNormBound (rightSteps L) lam →
        HasNativeJointRecovery H J KA KB L rho lam seq size depth := by
  let degree := Fintype.card A
  let kx := Fintype.card E * Fintype.card D
  let kz := Fintype.card C * Fintype.card F
  let k := max kx kz
  let d := parallelRoundInputBound degree
  let q := 1 - parallelStepFactor (rho / 2) degree lam (1 + 3 * (degree : ℝ) ^ 2)
  obtain ⟨roundCount, hRoundCount⟩ := parallelCircuitRounds_le_log degree Fintype.card_pos hρ hlam hγ
  let seq := indexedRecoveryCoefficient (degree ^ 2) kx + indexedRecoveryCoefficient (degree ^ 2) kz
  let size := 4 * (6 * 2 ^ (2 * k) + roundCount * (6 * 2 ^ d)) + 2
  let depth := 4 * k + roundCount * (2 * d)
  obtain ⟨xOrder, hxOrder⟩ := exists_exhaustive_localMove_order (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)
  obtain ⟨zOrder, hzOrder⟩ := exists_exhaustive_localMove_order (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)
  refine ⟨seq, size, depth, ?_⟩
  intro G _ _ _ L hG hH hJ hLeft hRight
  obtain ⟨N⟩ := exists_nativeNormalization L L H J hG hH hJ
  obtain ⟨xMoves, hxMoves⟩ := VertexMove.exists_exhaustive_order (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)
  obtain ⟨zMoves, hzMoves⟩ := VertexMove.exists_exhaustive_order (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)
  let n := Fintype.card (Face A A G)
  let logN := Nat.log 2 n + 2
  let c := nativeJointParallelCircuit L L H J KA KB xMoves zMoves rho lam
  have hLog : 0 < logN := by dsimp only [logN]; omega
  have hRounds : c.rounds ≤ roundCount * logN := by
    change parallelStoppingRounds q n ≤ _
    exact hRoundCount n
  obtain ⟨hSize, hDepth⟩ := nativeJointParallelCircuit_bounds L L H J KA KB xMoves zMoves rho lam rfl
  refine ⟨xOrder, zOrder, xMoves, zMoves, ?_, ?_, ?_⟩
  · change c.size ≤ size * n * logN
    calc
      _ ≤ 4 * n * (6 * 2 ^ (2 * k) + c.rounds * (6 * 2 ^ d)) + 2 * n := hSize
      _ ≤ 4 * n * ((6 * 2 ^ (2 * k)) * logN + (roundCount * logN) * (6 * 2 ^ d)) + (2 * n) * logN := by
        exact Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_right _ hLog) (Nat.mul_le_mul_right _ hRounds)))
          (Nat.le_mul_of_pos_right _ hLog)
      _ = _ := by dsimp only [size]; ring
  · change c.depth ≤ depth * logN
    calc
      _ ≤ 4 * k + c.rounds * (2 * d) := hDepth
      _ ≤ (4 * k) * logN + (roundCount * logN) * (2 * d) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hLog) (Nat.mul_le_mul_right _ hRounds)
      _ = _ := by dsimp only [depth]; ring
  · intro reported
    refine ⟨nativeIndexedWorklistOperations_le L L H J KA KB xOrder zOrder reported hxOrder hzOrder rfl, ?_⟩
    intro e
    dsimp only
    rw [nativeIndexedWorklistPauliCorrection_eq, nativeParallelPauliCorrection_of_circuit]
    intro budget
    obtain ⟨hx, hz⟩ := native_jointRecovery L L H J KA KB xOrder zOrder xMoves zMoves reported N
      hxOrder hzOrder hxMoves hzMoves e rfl hρ hlam hLeft hRight he heDual hγ budget
    unfold jointRecoveryCoefficient
    exact ⟨hx.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
      hz.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩

end

end QLDPCEncoding.Tanner
