import QLDPCEncoding.ControlledAddition
import QLDPCEncoding.NativeSyndromeWrite
import QLDPCEncoding.SyndromeFaceCircuit

/-!
# The clean Clifford circuit for syndrome writing

Compute the X support, apply the parallel controlled X gates and clear
the support. Repeat for Z. Both original syndrome words and all work
wires are preserved.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

abbrev NativePauliWriteWorkspace (A B C D G : Type) := ZSyndromeWorkspace A B D G ⊕ XSyndromeWorkspace A B C G

local notation "Σs" => NativeSyndromeSites E D C F G
local notation "W" => NativePauliWriteWorkspace A B C D G
local notation "Flags" => AdditionWires Σs (Face A B G) W
local notation "Data" => Qubit.QubitRegister (Face A B G)

abbrev nativeWorkspaceDecidableEq : DecidableEq W :=
  letI : DecidableEq (ZSyndromeWorkspace A B D G) := inferInstance
  letI : DecidableEq (XSyndromeWorkspace A B C G) := inferInstance
  inferInstanceAs (DecidableEq (ZSyndromeWorkspace A B D G ⊕ XSyndromeWorkspace A B C G))

attribute [local instance] nativeWorkspaceDecidableEq

abbrev nativePauliWriteFlagsDecidableEq : DecidableEq Flags :=
  letI : DecidableEq Σs := inferInstance
  letI : DecidableEq (Face A B G) := inferInstance
  letI : DecidableEq (ZSyndromeWorkspace A B D G) := inferInstance
  letI : DecidableEq (XSyndromeWorkspace A B C G) := inferInstance
  letI : DecidableEq W := inferInstance
  letI : DecidableEq (Face A B G ⊕ W) := inferInstance
  inferInstanceAs (DecidableEq (Σs ⊕ (Face A B G ⊕ W)))

attribute [local instance] nativePauliWriteFlagsDecidableEq

structure NativePauliWriteCircuit where
  xSupport : CleanAddition ((nativeZSyndromeLift (L := L) Q KA).comp
    (LinearMap.funLeft Bit Bit (Sum.inl : Bool × Face E D G → Σs))) W
  zSupport : CleanAddition ((nativeXSyndromeLift (R := R) P KB).comp
    (LinearMap.funLeft Bit Bit (Sum.inr : Bool × Face C F G → Σs))) W

namespace NativePauliWriteCircuit

variable {P Q KA KB}
variable (c : NativePauliWriteCircuit P Q KA KB)

def run : Module.End ℂ (Qubit.QubitRegister Flags ⊗[ℂ] Data) :=
  (c.zSupport.applyComputedPauli false).comp (c.xSupport.applyComputedPauli true)

theorem run_on_clean (s : Bits Σs) (ψ : Data) :
    c.run (ket Flags (additionWord s 0 0) ⊗ₜ[ℂ] ψ) =
      ket Flags (additionWord s 0 0) ⊗ₜ[ℂ] toQubitOperator (nativeSyndromeWritePauli P Q KA KB s) ψ := by
  rw [run, LinearMap.comp_apply, CleanAddition.applyComputedPauli_on_clean, CleanAddition.applyComputedPauli_on_clean]
  rw [nativeSyndromeWritePauli, toQubitOperator_binaryMul, Module.End.mul_apply]
  rfl

def gateCount : ℕ := 2 * (c.xSupport.layers.flatten.length + c.zSupport.layers.flatten.length) + 2 * Fintype.card (Face A B G)

def depth : ℕ := 2 * (c.xSupport.layers.length + c.zSupport.layers.length) + 2

end NativePauliWriteCircuit

include P Q in
theorem nativePauliWrite_workspace_le :
    Fintype.card (Face A B G) + Fintype.card W ≤ (9+2*Fintype.card A+2*Fintype.card B) * Fintype.card (Face A B G) := by
  let a := Fintype.card A
  let b := Fintype.card B
  let n := Fintype.card (Face A B G)
  let g := Fintype.card G
  have h₁ : a + 6 * Fintype.card C ≤ 4 * a := by have h := P.two_pivots_fit; omega
  have h₂ : b + 6 * Fintype.card D ≤ 4 * b := by have h := Q.two_pivots_fit; omega
  change n + Fintype.card (ZSyndromeWorkspace A B D G ⊕ XSyndromeWorkspace A B C G) ≤ (9+2*a+2*b) * n
  rw [Fintype.card_sum, card_ZSyndromeWorkspace, card_XSyndromeWorkspace]
  calc
    _ ≤ n + (a * (4 * b+2*b^2) * g + (4 * a+2*a^2) * b * g) := Nat.add_le_add_left (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h₂ _))) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right h₁ _)))) _
    _ = _ := by dsimp only [n, a, b, g]; simp only [Face, Fintype.card_prod]; ring
theorem exists_nativePauliWriteCircuit {a b : FastLine.Cost}
    (hA : FastLine.Implements (regularLine (P.pivot⁻¹).val) a)
    (hB : FastLine.Implements (regularLine (Q.pivot⁻¹).val) b)
    (wA : a.work ≤ Fintype.card (Face A A G)) (wB : b.work ≤ Fintype.card (Face B B G)) :
    let sizeA := 2 * (2 * (Fintype.card C * (Fintype.card B * Fintype.card F * Fintype.card G)) +
      Fintype.card B * P.syndromeEndpointGateBound a)
    let sizeB := 2 * (2 * (Fintype.card D * (Fintype.card A * Fintype.card E * Fintype.card G)) +
      Fintype.card A * Q.syndromeEndpointGateBound b)
    let depA := 2 * (2 * (Fintype.card B * Fintype.card F) + P.syndromeEndpointDepthBound a)
    let depB := 2 * (2 * (Fintype.card A * Fintype.card E) + Q.syndromeEndpointDepthBound b)
    ∃ c : NativePauliWriteCircuit P Q KA KB,
      c.gateCount ≤ 2 * (sizeA + sizeB) + 2 * Fintype.card (Face A B G) ∧ c.depth ≤ 2 * (depA + depB) + 2 := by
  obtain ⟨a, hgA, hdA⟩ := exists_nativeXSyndromeAdder (R := R) P KB hA wA
  obtain ⟨b, hgB, hdB⟩ := exists_nativeZSyndromeAdder (L := L) Q KA hB wB
  let CZ : Bool × Face C F G ↪ Σs := ⟨Sum.inr, Sum.inr_injective⟩
  let CX : Bool × Face E D G ↪ Σs := ⟨Sum.inl, Sum.inl_injective⟩
  let WZ : XSyndromeWorkspace A B C G ↪ W := ⟨Sum.inr, Sum.inr_injective⟩
  let WX : ZSyndromeWorkspace A B D G ↪ W := ⟨Sum.inl, Sum.inl_injective⟩
  let c : NativePauliWriteCircuit P Q KA KB := ⟨b.onSubregisters CX WX, a.onSubregisters CZ WZ⟩
  have ha := a.onSubregisters_resources CZ WZ
  have hb := b.onSubregisters_resources CX WX
  refine ⟨c, ?_, ?_⟩
  · dsimp only [NativePauliWriteCircuit.gateCount, c]
    rw [ha.1, hb.1]
    omega
  · dsimp only [NativePauliWriteCircuit.depth, c]
    rw [ha.2, hb.2]
    omega

end

end QLDPCEncoding
