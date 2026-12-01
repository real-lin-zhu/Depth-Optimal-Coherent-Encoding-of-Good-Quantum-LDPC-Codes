import QLDPCEncoding.CompiledCongruenceNativeFamily
import QLDPCEncoding.CongruenceIndexedListingWork

/-!
# Counted listings for the certified native family

The fixed data that supply the code and its native encoder also supply the
binary listing. The compiler emits that circuit and both check families.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

/-- One choice of local data provides the good code, the certified emitted
circuit, and a counted binary listing at all congruence levels. -/
theorem exists_countedCompiledNativeFamily (rate : ℝ) (hRate0 : 0 < rate) (hRate1 : rate < 1) :
    ∃ (k₀ k₁ m r e f : ℕ) (fixed : FixedFamilyData k₀ k₁ m r e f)
      (H J : Matrix (Fin r) (NativeLabel k₀ k₁ m) Bit)
      (KA : Module.Basis (Fin e) Bit (LinearMap.ker H.mulVecLin))
      (KB : Module.Basis (Fin f) Bit (LinearMap.ker J.mulVecLin)) (distance : ℝ) (C : ℕ),
      0 < distance ∧ HasLogarithmicCompilationResources fixed ∧
        ∀ t : ℕ,
          let G := familyGroup fixed.seedMatrix t
          let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
          let _ : DecidableEq G := Classical.decEq _
          let L := familyLabels fixed.seedMatrix t k₁ m
          let n := Fintype.card (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) G)
          let output := compileIndexedBitStreamsWithWork fixed t
          2 ^ (8 * t) ≤ n ∧
            HasGoodLogarithmicNativeCode L L H J KA KB rate distance ∧
            HasCertifiedOutput fixed t H J KA KB ∧
            output.value = encodeOutput fixed (compile fixed t) ∧
            output.work ≤ C * n * (Nat.log 2 n) ^ 8 := by
  obtain ⟨k₀, k₁, m, r, e, f, fixed, H, J, KA, KB, distance, hDistance, _, _, hResource, hFamily⟩ :=
    exists_compiledNativeFamily rate hRate0 hRate1
  obtain ⟨C, hWork⟩ := compileIndexedBitStreamsWithWork_nearLinear fixed
  refine ⟨k₀, k₁, m, r, e, f, fixed, H, J, KA, KB, distance, C, hDistance, hResource, fun t => ?_⟩
  obtain ⟨hSize, hCode, hOutput⟩ := hFamily t
  exact ⟨by simpa only [slThreeSeed_card] using hSize, hCode, hOutput,
    (compileIndexedBitStreamsWithWork_value fixed t).trans (compileBitStreams_eq fixed t), hWork t⟩

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
