import QLDPCEncoding.LocalPlan
import QLDPCEncoding.SystematicEncoder
import QLDPCEncoding.ParallelLineCircuit
import QLDPCEncoding.SystematicLine

/-!
# The complete CNOT part of the encoder

Compile the left inverse transpose and the right forward change on the
physical faces. Each local label gate runs at every address in parallel.
The CNOT schedule implements the exact basis permutation of the encoder.
-/

namespace QLDPCEncoding

open QEC.Semantics

noncomputable section

theorem exists_parallelLocalCircuit {A K W : Type} [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K] [DecidableEq W]
    (place : K × A ≃ W) (M : (Matrix A A Bit)ˣ) (T : Module.End Bit (Bits W))
    (hT : ∀ (x : Bits W) k a, T x (place (k, a)) = M.val.mulVec (fun j => x (place (k, j))) a) :
    ∃ layers : List (List (CNOT W)), CNOT.ValidLayers layers ∧ CNOT.linearRun layers.flatten = T ∧
      layers.flatten.length ≤ Fintype.card K * (Fintype.card A * Fintype.card A) ∧
      layers.length ≤ Fintype.card A * Fintype.card A := by
  obtain ⟨c⟩ := LocalPlan.exists_plan M
  let o := (AdditiveFFT.WireOrder.numbered (Fintype.equivFin K).symm).toVisitOrder
  exact ⟨_,c.spread_spec o place T hT⟩

variable {A B C D G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

/-- An addressed schedule with the checked binary action realizes the
systematic encoder on arbitrary logical states. -/
theorem systematicEncode_eq_of_circuit (layers : List (List (CNOT (Face A B G))))
    (h : CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap) :
    (coherent (CNOT.runPermutation layers.flatten)).toLinearIsometry.comp
        (prepareCoordinates (systematicXSites P Q) (systematicZSites P Q)) = systematicEncode P Q := by
  let N := systematicNormalizer P Q
  have hp : CNOT.runPermutation layers.flatten = N.symm.toEquiv := by
    apply Equiv.ext
    intro x
    change CNOT.run layers.flatten x = N.symm x
    rw [← CNOT.linearRun_apply, h]
    rfl
  have hu : coherent (CNOT.runPermutation layers.flatten) = (coherent N.toEquiv).symm := by
    rw [hp]
    apply (EuclideanSpace.basisFun (Bits (Face A B G)) ℂ).toBasis.ext_linearIsometryEquiv
    intro x
    change coherent N.symm.toEquiv (ket (Face A B G) x) = (coherent N.toEquiv).symm (ket (Face A B G) x)
    apply (coherent N.toEquiv).injective
    rw [LinearIsometryEquiv.apply_symm_apply, coherent_apply_ket, coherent_apply_ket]
    exact congrArg (ket (Face A B G)) (N.apply_symm_apply x)
  rw [hu]
  rfl

end

end QLDPCEncoding
