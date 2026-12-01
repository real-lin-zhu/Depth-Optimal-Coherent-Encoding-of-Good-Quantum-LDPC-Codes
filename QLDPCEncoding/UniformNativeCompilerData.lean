import QLDPCEncoding.NativeEncoderCompilation
import QLDPCEncoding.UniformSystematicPivots

/-!
# Compiler inputs fixed across a family

The pivot labels, local change, inverse augmentation and local CNOT list
depend on the local check and label pairing. Choose them at one level
and certify the same data against the pivot at every level.
-/

namespace QLDPCEncoding.NativeEncoderCompilation

open CNOTProgram

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A]

structure FixedPivotData (A C : Type) [Fintype A] [Fintype C] [DecidableEq A] where
  localData : LocalInverseData A C
  inputCount : ℕ
  inputOrder : Fin inputCount ≃ ↥localData.layout.inputLabels
  normalizer : Matrix C C Bit
  localGates : List (CNOT A)

def FixedPivotData.listing {X : Type} {a c : ℕ} (fixed : FixedPivotData A C)
    (labels : Fin a ≃ A) (rows : Fin c ≃ C) (generator : A → X) :
    InverseListingData A C ↥fixed.localData.layout.inputLabels X :=
  ⟨a, c, fixed.inputCount, labels, rows, fixed.inputOrder, generator, fixed.normalizer⟩

variable [DecidableEq C]

theorem exists_fixedPivotData {G : ℕ → Type}
    [∀ t, Group (G t)] [∀ t, Fintype (G t)]
    (labels : ∀ t, PairedLabels A (G t)) (H : Matrix C A Bit)
    (hG : ∀ t, IsPGroup 2 (G t)) (hflip : ∀ t, (labels t).inverse = (labels 0).inverse)
    (hrank : Function.Surjective (augmentedEndpointStack (labels 0) H).mulVec)
    (inverseLocal : Bool) :
    ∃ fixed : FixedPivotData A C,
      fixed.localGates.length ≤ Fintype.card A * Fintype.card A ∧
      ∀ t, ∃ P : SystematicNativePivot (labels t) H,
        fixed.localData = ofPivot P ∧
        fixed.normalizer * ((H.submatrix id (labels t).inverse) *
          P.localChange.val.submatrix id P.second) = 1 ∧
        ∀ x, CNOT.run fixed.localGates x =
          (if inverseLocal then P.localChange⁻¹ else P.localChange).val.mulVec x := by
  obtain ⟨P⟩ := exists_systematicNativePivot (hG 0) (labels 0) H hrank
  obtain ⟨N, hN⟩ := P.exists_localInverse
  let U := if inverseLocal then P.localChange⁻¹ else P.localChange
  obtain ⟨gates, hgates, hrun⟩ := exists_localMatrixCircuit U.val U.isUnit
  let data := ofPivot P
  let order := (Fintype.equivFin (↥data.layout.inputLabels)).symm
  refine ⟨⟨data, _, order, N, gates⟩, hgates, ?_⟩
  intro t
  obtain ⟨Q, hf, hs, hc⟩ := P.exists_same_localData (labels t) (hflip t) (hG t)
  have hl : Q.layout = P.layout := by
    unfold SystematicNativePivot.layout
    congr 1
  refine ⟨Q, ?_, ?_, ?_⟩
  · dsimp only [data, ofPivot]
    rw [hl, hc, hflip t]
  · simpa only [hflip t, hc, hs] using hN
  · intro x
    simpa only [hc] using hrun x

end QLDPCEncoding.NativeEncoderCompilation
