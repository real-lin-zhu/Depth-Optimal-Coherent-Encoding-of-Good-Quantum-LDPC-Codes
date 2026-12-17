import QLDPCEncoding.CSSEncoderExtension
import QLDPCEncoding.ColoredExtraction
import QLDPCEncoding.NativeCheckColoring

namespace QLDPCEncoding.CSSEncoderExtension

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

variable {I K Z X W : Type}
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

local notation "Syn" => Z ⊕ X
local notation "Flags" => AdditionWires Syn I W
local notation "Data" => Qubit.QubitRegister I

variable (P : Bits I →ₗ[Bit] Bits Z) (Q : Bits I →ₗ[Bit] Bits X)
  (orthogonal : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
  (TZ : Bits Z →ₗ[Bit] Bits I) (TX : Bits X →ₗ[Bit] Bits I)
  (rightZ : ∀ s, P (TZ s) = s) (rightX : ∀ s, Q (TX s) = s)

/-- Check words in the same order as the syndrome input wires. -/
def checkWord : Syn → Bits I := Sum.elim (parityCheckRow P) (parityCheckRow Q)

private def xType : Syn → Bool := Sum.elim (fun _ => false) (fun _ => true)

private def flag : Syn ↪ Flags := ⟨Sum.inl, Sum.inl_injective⟩

/-- The additional stages of Lemma 6.1 given the two right-inverse adders.
The adder input registers are embedded in the syndrome register. The
returned flag, support, and workspace qubits are all clean. -/
theorem exists_extensionStages
    (encoder : Qubit.QubitRegister K →ₗᵢ[ℂ] Data)
    (encoderRange : LinearMap.range encoder.toLinearMap = sector P Q orthogonal 0)
    (az : CleanAddition (TZ.comp (LinearMap.funLeft Bit Bit (Sum.inl : Z → Syn))) W)
    (ax : CleanAddition (TX.comp (LinearMap.funLeft Bit Bit (Sum.inr : X → Syn))) W)
    (weight degree : ℕ) (hw : ∀ a, (hammingSupport (checkWord P Q a)).card ≤ weight)
    (hd : ∀ i, (checksContaining (hammingSupport ∘ checkWord P Q) i).card ≤ degree) :
    ∃ layers : List (List (CheckExtractionGate Flags I)),
      (∀ layer ∈ layers, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      (∀ w : Bits (Syn ⊕ K),
        (layers.flatten.map CheckExtractionGate.operator).prod
          (ax.applyComputedPauli false (az.applyComputedPauli true
            (ket Flags (additionWord (w ∘ Sum.inl) 0 0) ⊗ₜ[ℂ] encoder (ket K (w ∘ Sum.inr))))) =
          ket Flags 0 ⊗ₜ[ℂ] unitary P Q orthogonal TZ TX rightZ rightX encoder encoderRange (ket (Syn ⊕ K) w)) ∧
      layers.flatten.length ≤ (weight + 2) * Fintype.card Syn ∧
      layers.length ≤ (weight + 2) * (weight * degree + 1) := by
  obtain ⟨color, hc⟩ := exists_checkColoring (hammingSupport ∘ checkWord P Q) weight degree hw hd
  let colors := (Finset.univ : Finset (Fin (weight * degree + 1))).toList
  let order := coloredCheckOrder color colors
  let layers := coloredExtractionLayers (flag (Z := Z) (X := X) (I := I) (W := W))
    xType (checkWord P Q) color colors
  have horder : order.Nodup := coloredCheckOrder_nodup color colors (Finset.nodup_toList _)
  have hall (a : Syn) : a ∈ order :=
    (mem_coloredCheckOrder color colors a).mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hcard : order.length = Fintype.card Syn := by
    have he : order.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (hall a)
    rw [← List.toFinset_card_of_nodup horder, he, Finset.card_univ]
  have hvalid := coloredExtractionLayers_correct
    (flag (Z := Z) (X := X) (I := I) (W := W)) xType (checkWord P Q) color colors hc
  have hb := coloredExtractionLayers_bounds
    (flag (Z := Z) (X := X) (I := I) (W := W)) xType (checkWord P Q) color colors weight hw
  refine ⟨layers, hvalid.1, ?_, hb.1.trans_eq (congrArg ((weight + 2) * ·) hcard), ?_⟩
  · intro w
    let ψ := unitary P Q orthogonal TZ TX rightZ rightX encoder encoderRange (ket (Syn ⊕ K) w)
    have hs := diagonalizes P Q orthogonal TZ TX rightZ rightX encoder encoderRange w
    have he :
        purePauliOperator false ((TX.comp (LinearMap.funLeft Bit Bit (Sum.inr : X → Syn))) (w ∘ Sum.inl))
          (purePauliOperator true ((TZ.comp (LinearMap.funLeft Bit Bit (Sum.inl : Z → Syn))) (w ∘ Sum.inl))
            (encoder (ket K (w ∘ Sum.inr)))) = ψ := by
      rw [show ψ = _ from unitary_on_ket P Q orthogonal TZ TX rightZ rightX encoder encoderRange w,
        writePauli, toQubitOperator_binaryMul, Module.End.mul_apply]
      rfl
    rw [CleanAddition.applyComputedPauli_on_clean, CleanAddition.applyComputedPauli_on_clean, he, hvalid.2]
    apply extractionProduct_erase _ _ order horder hall _ (w ∘ Sum.inl) ψ
    · intro a
      rfl
    · intro f hf
      cases f with
      | inl a => exact (hf ⟨a, rfl⟩).elim
      | inr a => cases a <;> rfl
    · intro a
      have hop : purePauliOperator (xType a) (checkWord P Q a) =
          toQubitOperator (binaryCSSParityCheckGenerators P Q a) := by cases a <;> rfl
      rw [hop]
      exact hs a
  · simpa only [colors, Finset.length_toList, Finset.card_univ, Fintype.card_fin] using hb.2

omit [Fintype Z] [Fintype X] [Fintype W] in
/-- Sizes of the two compute–control–uncompute stages before flag erasure. -/
theorem writer_resource_bounds
    (az : CleanAddition (TZ.comp (LinearMap.funLeft Bit Bit (Sum.inl : Z → Syn))) W)
    (ax : CleanAddition (TX.comp (LinearMap.funLeft Bit Bit (Sum.inr : X → Syn))) W)
    {S D : ℕ} (sz : az.layers.flatten.length ≤ S) (sx : ax.layers.flatten.length ≤ S)
    (dz : az.layers.length ≤ D) (dx : ax.layers.length ≤ D) :
    (2 * az.layers.flatten.length + Fintype.card I) +
      (2 * ax.layers.flatten.length + Fintype.card I) ≤ 4 * S + 2 * Fintype.card I ∧
    (2 * az.layers.length + 1) + (2 * ax.layers.length + 1) ≤ 4 * D + 2 := by
  omega

end
end QLDPCEncoding.CSSEncoderExtension
