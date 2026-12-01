import QLDPCEncoding.NativeParallelCircuit
import QLDPCEncoding.TannerMeasuredIndexedRecovery

/-!
# Linear indexed work on the native check indices
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.PauliSymplectic

noncomputable section

variable {A B C D E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
  (xOrder : List (LocalMove (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
  (zOrder : List (LocalMove (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))
  (reported : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G)))

def nativeIndexedWorklistPauliCorrection : Binary (Face A B G) :=
  pauliOfComponents
    (measuredIndexedWorklistCorrection L R (nativeZChecks L R H J KA) nativeZCheckVertex true (reported ∘ Sum.inl) xOrder)
    (measuredIndexedWorklistCorrection L R (nativeXChecks L R H J KB) nativeXCheckVertex false (reported ∘ Sum.inr) zOrder)

theorem nativeIndexedWorklistPauliCorrection_eq :
    nativeIndexedWorklistPauliCorrection L R H J KA KB xOrder zOrder reported =
      nativeWorklistPauliCorrection L R H J KA KB xOrder zOrder reported := by
  unfold nativeIndexedWorklistPauliCorrection nativeWorklistPauliCorrection
  rw [measuredIndexedWorklistCorrection_eq, measuredIndexedWorklistCorrection_eq]
  rfl

def nativeIndexedWorklistOperations : ℕ :=
  measuredIndexedWorklistOperations L R (nativeZChecks L R H J KA) nativeZCheckVertex true (reported ∘ Sum.inl) xOrder +
    measuredIndexedWorklistOperations L R (nativeXChecks L R H J KB) nativeXCheckVertex false (reported ∘ Sum.inr) zOrder

/-- Both sequential components together take linear indexed work at
fixed local degree, including their initialization and output. -/
theorem nativeIndexedWorklistOperations_le [Nonempty A] [Nonempty B] (hx : ∀ m, m ∈ xOrder)
    (hz : ∀ m, m ∈ zOrder) (hΔ : Fintype.card B = Fintype.card A) :
    let d := Fintype.card A ^ 2
    let kx := Fintype.card E * Fintype.card D
    let kz := Fintype.card C * Fintype.card F
    nativeIndexedWorklistOperations L R H J KA KB xOrder zOrder reported ≤
      (indexedRecoveryCoefficient d kx + indexedRecoveryCoefficient d kz) * Fintype.card (Face A B G) := by
  dsimp only
  rw [add_mul]
  exact Nat.add_le_add
    (measuredIndexedWorklistOperations_le L R (nativeZChecks L R H J KA) nativeZCheckVertex true (reported ∘ Sum.inl)
      xOrder hx hΔ _ (nativeCheckVertex_card_le nativeZCheckVertex fun _ => rfl))
    (measuredIndexedWorklistOperations_le L R (nativeXChecks L R H J KB) nativeXCheckVertex false (reported ∘ Sum.inr)
      zOrder hz hΔ _ (nativeCheckVertex_card_le nativeXCheckVertex fun _ => rfl))

end

end QLDPCEncoding.Tanner
