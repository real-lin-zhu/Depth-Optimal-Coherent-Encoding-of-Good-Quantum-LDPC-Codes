import QLDPCEncoding.FastEndpoint

/-!
# Controlled support strings on the original faces

The local dual and endpoint additions run on independent fibers of the
face registers. The two corner maps add to the same output, reusing
the clean workspace.
-/

namespace QLDPCEncoding
open FastLine

noncomputable section

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace CleanAddition

section Fibers

variable {I J G W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq G] [DecidableEq W]
variable {T : Line I G →ₗ[Bit] Line J G} (a : CleanAddition T W)

theorem exists_leftLineAdder (K : Type) [Fintype K] [DecidableEq K] :
    ∃ b : CleanAddition (leftLine (B := K) T) (K × W),
      b.layers.flatten.length = Fintype.card K * a.layers.flatten.length ∧ b.layers.length = a.layers.length := by
  let p := a.parallel K
  let eI : K × (I × G) ≃ Face I K G := ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.refl I).prodCongr (Equiv.prodComm G K))
  let eJ : K × (J × G) ≃ Face J K G := ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.refl J).prodCongr (Equiv.prodComm G K))
  let b := p.reindex eI eJ
  have he : (LinearEquiv.funCongrLeft Bit Bit eJ.symm).toLinearMap.comp
      ((fiberMap K T).comp (LinearEquiv.funCongrLeft Bit Bit eI).toLinearMap) = leftLine (B := K) T := by
    rfl
  rw [← he]
  exact ⟨b, (p.reindex_resources eI eJ).1.trans (a.parallel_resources K).1,
    (p.reindex_resources eI eJ).2.trans (a.parallel_resources K).2⟩

theorem exists_rightLineAdder (K : Type) [Fintype K] [DecidableEq K] :
    ∃ b : CleanAddition (rightLine (A := K) T) (K × W),
      b.layers.flatten.length = Fintype.card K * a.layers.flatten.length ∧ b.layers.length = a.layers.length :=
  ⟨a.parallel K, a.parallel_resources K⟩

end Fibers

section TwoCorners

variable {I J W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
variable {T : Bool → Bits I →ₗ[Bit] Bits J}

private def cornerEmbedding (i : Bool) : I ↪ Bool × I := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

def twoCorners (a₀ : CleanAddition (T false) W) (a₁ : CleanAddition (T true) W) :
    CleanAddition ((T false).comp (LinearMap.funLeft Bit Bit (Prod.mk false)) +
      (T true).comp (LinearMap.funLeft Bit Bit (Prod.mk true))) W :=
  (a₀.onSubregisters (cornerEmbedding false) (Function.Embedding.refl W)).add
    (a₁.onSubregisters (cornerEmbedding true) (Function.Embedding.refl W))

theorem twoCorners_resources (a₀ : CleanAddition (T false) W) (a₁ : CleanAddition (T true) W) :
    (twoCorners a₀ a₁).layers.flatten.length = a₀.layers.flatten.length + a₁.layers.flatten.length ∧
      (twoCorners a₀ a₁).layers.length = a₀.layers.length + a₁.layers.length := by
  let b₀ := a₀.onSubregisters (cornerEmbedding false) (Function.Embedding.refl W)
  let b₁ := a₁.onSubregisters (cornerEmbedding true) (Function.Embedding.refl W)
  have h := b₀.add_resources b₁
  have h₀ := a₀.onSubregisters_resources (cornerEmbedding false) (Function.Embedding.refl W)
  have h₁ := a₁.onSubregisters_resources (cornerEmbedding true) (Function.Embedding.refl W)
  exact ⟨h.1.trans (congrArg₂ (· + ·) h₀.1 h₁.1), h.2.trans (congrArg₂ (· + ·) h₀.2 h₁.2)⟩

end TwoCorners

end CleanAddition

section Dual

variable {A C E G : Type} [Group G] [Fintype A] [Fintype E] [Fintype G]
  [DecidableEq A] [DecidableEq E] [DecidableEq G]

private theorem exists_kernelDualLineAdder (H : Bits A →ₗ[Bit] Bits C) (K : Module.Basis E Bit (LinearMap.ker H))
    (view : Equiv.Perm (A × G)) :
    ∃ a : CleanAddition (kernelDualLineLift H K view) Empty,
      a.layers.flatten.length ≤ Fintype.card A * Fintype.card E * Fintype.card G ∧
        a.layers.length ≤ Fintype.card A * Fintype.card E := by
  let T := kernelDualMap H K
  let layers := addresswiseAddition T view
  have h := addresswiseAddition_resources T view
  let a := CleanAddition.ofTwoRegisters (T := kernelDualLineLift H K view) layers h.1 (run_addresswiseAddition T view)
  have he := CleanAddition.ofTwoRegisters_resources (T := kernelDualLineLift H K view) layers h.1
    (run_addresswiseAddition T view)
  exact ⟨a, he.1.le.trans h.2.1, he.2.le.trans h.2.2⟩

end Dual

section Native

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G]
variable {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

abbrev XSyndromeWorkspace (A B C G : Type) := Face C B G ⊕ ((C × Empty) ⊕ (B × SyndromeEndpointWorkspace A C G))
abbrev ZSyndromeWorkspace (A B D G : Type) := Face A D G ⊕ ((D × Empty) ⊕ (A × SyndromeEndpointWorkspace B D G))

private theorem exists_nativeXCornerAdder (i : Bool) {c : Cost}
    (ha : Implements (regularLine (P.pivot⁻¹).val) c)
    (hw : c.work ≤ Fintype.card (Face A A G)) :
    ∃ a : CleanAddition (nativeXCornerLift (R := R) P KB i) (XSyndromeWorkspace A B C G),
      a.layers.flatten.length ≤ 2 * (Fintype.card C * (Fintype.card B * Fintype.card F * Fintype.card G)) +
        Fintype.card B * P.syndromeEndpointGateBound c ∧
      a.layers.length ≤ 2 * (Fintype.card B * Fintype.card F) + P.syndromeEndpointDepthBound c := by
  obtain ⟨v, vg, vd⟩ := exists_kernelDualLineAdder J.mulVecLin KB (R.rightOrientation i)
  obtain ⟨l, lg, ld⟩ := P.exists_leftSyndromeEndpointAdder i ha hw
  obtain ⟨v', vg', vd'⟩ := v.exists_rightLineAdder C
  obtain ⟨l', lg', ld'⟩ := l.exists_leftLineAdder B
  have hs := v'.compose_resources l'
  refine ⟨v'.compose l', ?_, ?_⟩
  · rw [hs.1, vg', lg']
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vg)) (Nat.mul_le_mul_left _ lg)
  · rw [hs.2, vd', ld']
    exact Nat.add_le_add (Nat.mul_le_mul_left _ vd) ld

private theorem exists_nativeZCornerAdder (i : Bool) {c : Cost}
    (ha : Implements (regularLine (Q.pivot⁻¹).val) c)
    (hw : c.work ≤ Fintype.card (Face B B G)) :
    ∃ a : CleanAddition (nativeZCornerLift (L := L) Q KA i) (ZSyndromeWorkspace A B D G),
      a.layers.flatten.length ≤ 2 * (Fintype.card D * (Fintype.card A * Fintype.card E * Fintype.card G)) +
        Fintype.card A * Q.syndromeEndpointGateBound c ∧
      a.layers.length ≤ 2 * (Fintype.card A * Fintype.card E) + Q.syndromeEndpointDepthBound c := by
  obtain ⟨v, vg, vd⟩ := exists_kernelDualLineAdder H.mulVecLin KA (L.leftOrientation (!i))
  obtain ⟨l, lg, ld⟩ := SystematicNativePivot.exists_rightSyndromeEndpointAdder R Q i ha hw
  obtain ⟨v', vg', vd'⟩ := v.exists_leftLineAdder D
  obtain ⟨l', lg', ld'⟩ := l.exists_rightLineAdder A
  have hs := v'.compose_resources l'
  refine ⟨v'.compose l', ?_, ?_⟩
  · rw [hs.1, vg', lg']
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vg)) (Nat.mul_le_mul_left _ lg)
  · rw [hs.2, vd', ld']
    exact Nat.add_le_add (Nat.mul_le_mul_left _ vd) ld

theorem exists_nativeXSyndromeAdder {c : Cost}
    (ha : Implements (regularLine (P.pivot⁻¹).val) c)
    (hw : c.work ≤ Fintype.card (Face A A G)) :
    ∃ a : CleanAddition (nativeXSyndromeLift (R := R) P KB) (XSyndromeWorkspace A B C G),
      a.layers.flatten.length ≤ 2 * (2 * (Fintype.card C * (Fintype.card B * Fintype.card F * Fintype.card G)) +
        Fintype.card B * P.syndromeEndpointGateBound c) ∧
      a.layers.length ≤ 2 * (2 * (Fintype.card B * Fintype.card F) + P.syndromeEndpointDepthBound c) := by
  obtain ⟨a₀, g₀, d₀⟩ := exists_nativeXCornerAdder (R := R) P KB false ha hw
  obtain ⟨a₁, g₁, d₁⟩ := exists_nativeXCornerAdder (R := R) P KB true ha hw
  have he := CleanAddition.twoCorners_resources (T := nativeXCornerLift (R := R) P KB) a₀ a₁
  exact ⟨CleanAddition.twoCorners (T := nativeXCornerLift (R := R) P KB) a₀ a₁,
    he.1.le.trans (by omega), he.2.le.trans (by omega)⟩

theorem exists_nativeZSyndromeAdder {c : Cost}
    (ha : Implements (regularLine (Q.pivot⁻¹).val) c)
    (hw : c.work ≤ Fintype.card (Face B B G)) :
    ∃ a : CleanAddition (nativeZSyndromeLift (L := L) Q KA) (ZSyndromeWorkspace A B D G),
      a.layers.flatten.length ≤ 2 * (2 * (Fintype.card D * (Fintype.card A * Fintype.card E * Fintype.card G)) +
        Fintype.card A * Q.syndromeEndpointGateBound c) ∧
      a.layers.length ≤ 2 * (2 * (Fintype.card A * Fintype.card E) + Q.syndromeEndpointDepthBound c) := by
  obtain ⟨a₀, g₀, d₀⟩ := exists_nativeZCornerAdder (L := L) Q KA false ha hw
  obtain ⟨a₁, g₁, d₁⟩ := exists_nativeZCornerAdder (L := L) Q KA true ha hw
  have he := CleanAddition.twoCorners_resources (T := nativeZCornerLift (L := L) Q KA) a₀ a₁
  exact ⟨CleanAddition.twoCorners (T := nativeZCornerLift (L := L) Q KA) a₀ a₁,
    he.1.le.trans (by omega), he.2.le.trans (by omega)⟩

theorem card_XSyndromeWorkspace :
    Fintype.card (XSyndromeWorkspace A B C G) =
      (Fintype.card A + 6 * Fintype.card C + 2*Fintype.card A^2) * Fintype.card B * Fintype.card G := by
  simp [XSyndromeWorkspace, SyndromeEndpointWorkspace, SyndromeLineBanks, AdditionWires, Face]
  ring

theorem card_ZSyndromeWorkspace :
    Fintype.card (ZSyndromeWorkspace A B D G) =
      Fintype.card A * (Fintype.card B + 6 * Fintype.card D + 2*Fintype.card B^2) * Fintype.card G := by
  simp [ZSyndromeWorkspace, SyndromeEndpointWorkspace, SyndromeLineBanks, AdditionWires, Face]
  ring

end Native

end

end QLDPCEncoding
