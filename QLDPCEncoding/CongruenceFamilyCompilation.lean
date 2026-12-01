import QLDPCEncoding.CongruenceFamilyAddresses
import QLDPCEncoding.OrderedNativeChecks
import QLDPCEncoding.UniformNativeCompilerData

/-!
# Check and gate generation from the congruence level

All local matrices, orders and circuit lists are fixed inputs. The group
table, address enumeration and inverse period are computed from the level.
The check and circuit lists use the same packed address type.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination CNOTProgram
open NativeEncoderCompilation (FixedPivotData)

private def walkPowerLabelDecidableEq {I : Type*} [DecidableEq I] :
    (k : ℕ) → DecidableEq (WalkPowerLabel I k)
  | 0 => inferInstanceAs (DecidableEq I)
  | k + 1 =>
    let _ := walkPowerLabelDecidableEq (I := I) k
    inferInstanceAs (DecidableEq (WalkPowerLabel I k × WalkPowerLabel I k))

abbrev NativePair (k₀ k₁ m : ℕ) := ExtensionPairIndex SLThreeLazyLabel k₀ k₁ m
abbrev NativeLabel (k₀ k₁ m : ℕ) := Bool × NativePair k₀ k₁ m

instance seedLabelDecidableEq (k : ℕ) : DecidableEq (AmplifiedSeedLabel SLThreeLazyLabel k) :=
  letI := walkPowerLabelDecidableEq (I := SLThreeLazyLabel) k
  inferInstanceAs (DecidableEq (Bool × (Fin 96 × WalkPowerLabel SLThreeLazyLabel k)))

instance nativePairDecidableEq (k₀ k₁ m : ℕ) : DecidableEq (NativePair k₀ k₁ m) :=
  letI := walkPowerLabelDecidableEq (I := Bool × Bool × AmplifiedSeedLabel SLThreeLazyLabel k₀) k₁
  inferInstanceAs (DecidableEq
    (Fin (m + 1) × WalkPowerLabel (Bool × Bool × AmplifiedSeedLabel SLThreeLazyLabel k₀) k₁))

instance nativeLabelDecidableEq (k₀ k₁ m : ℕ) : DecidableEq (NativeLabel k₀ k₁ m) :=
  inferInstanceAs (DecidableEq (Bool × NativePair k₀ k₁ m))

abbrev SeedMatrix (k₀ : ℕ) :=
  Matrix (AmplifiedSeedCheck SLThreeLazyLabel k₀) (AmplifiedSeedLabel SLThreeLazyLabel k₀) Bit

structure FixedFamilyData (k₀ k₁ m r e f : ℕ) where
  seedCount : ℕ
  seedOrder : Fin seedCount ≃ AmplifiedSeedLabel SLThreeLazyLabel k₀
  seedMatrix : SeedMatrix k₀
  pairCount : ℕ
  pairOrder : Fin pairCount ≃ NativePair k₀ k₁ m
  left : FixedPivotData (NativeLabel k₀ k₁ m) (Fin r)
  right : FixedPivotData (NativeLabel k₀ k₁ m) (Fin r)
  leftKernel : Fin e → Bits (NativeLabel k₀ k₁ m)
  rightKernel : Fin f → Bits (NativeLabel k₀ k₁ m)

structure CompilationOutput (A X : Type) (r e f : ℕ) where
  xChecks : List ((Bool × Face (Fin r) (Fin f) X) × List (Face A A X))
  zChecks : List ((Bool × Face (Fin e) (Fin r) X) × List (Face A A X))
  gates : List (Face A A X) × List (List (CNOT (Face A A X)))

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

def FixedFamilyData.labelOrder : Fin (2 * fixed.pairCount) ≃ NativeLabel k₀ k₁ m :=
  finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr fixed.pairOrder)

abbrev FixedFamilyData.address (t : ℕ) :=
  ExtensionAddress (familyBasisTable fixed.seedOrder t fixed.seedMatrix).size t

def compileUsing (t : ℕ) (table : State (fixed.seedCount * 2 ^ (8 * t)))
    (mul : ExtensionAddress table.size t → ExtensionAddress table.size t → ExtensionAddress table.size t)
    (inv : ExtensionAddress table.size t → ExtensionAddress table.size t)
    (gen : NativeLabel k₀ k₁ m → ExtensionAddress table.size t) :
    CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress table.size t) r e f :=
  let addresses := extensionOrdinal table.size t
  let labels := fixed.labelOrder
  let flip := fun p : NativeLabel k₀ k₁ m => (!p.1, p.2)
  let rows := Equiv.refl (Fin r)
  let fibers := finProdFinEquiv.symm.trans (labels.prodCongr addresses)
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let period := familyPeriodExponent t r
  { xChecks := OrderedNativeChecks.emitX mul gen gen flip flip labels labels rows
      (Equiv.refl (Fin f)) addresses fixed.left.localData.check fixed.rightKernel
    zChecks := OrderedNativeChecks.emitZ mul gen gen flip flip labels labels (Equiv.refl (Fin e))
      rows addresses fixed.leftKernel fixed.right.localData.check
    gates := NativeEncoderCompilation.emitFromLocal fixed.left.localData fixed.right.localData
      (fixed.left.listing labels rows gen) (fixed.right.listing labels rows (inv ∘ gen))
      addresses mul inv period period fibers fibers fixed.pairOrder pair fixed.pairOrder pair
      fixed.left.localGates fixed.right.localGates }

def compile (t : ℕ) : CompilationOutput (NativeLabel k₀ k₁ m) (fixed.address t) r e f :=
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  compileUsing fixed t table (multiplyExtension table) (invertExtension table)
    (familyGeneratorAddress fixed.seedOrder t table k₁ m)

noncomputable section

open NativeEncoderCompilation (MatchesNormalizer ofPivot)
open OrderedNativeChecks (MatchesChecks)
open QEC.Coding

abbrev familyGroup (M : SeedMatrix k₀) (t : ℕ) :=
  CayleyEdgeExtension (seedGenerators t k₀) (Matrix.toLin' M)

@[instance_reducible] def familyGroupFintype (M : SeedMatrix k₀) (t : ℕ) : Fintype (familyGroup M t) :=
  cayleyEdgeExtensionFintype (seedGenerators t k₀) (Matrix.toLin' M)

def familyLabels (M : SeedMatrix k₀) (t k₁ m : ℕ) :
    PairedLabels (NativeLabel k₀ k₁ m) (familyGroup M t) :=
  pairedPowerLabels (cayleyExtensionLazyGenerator (seedGenerators t k₀) (Matrix.toLin' M)) k₁ m

set_option maxHeartbeats 1000000 in
/-- One output lists the two literal check families and implements their exact encoder. -/
theorem compile_spec (t : ℕ) (H J : Matrix (Fin r) (NativeLabel k₀ k₁ m) Bit)
    (KA : Module.Basis (Fin e) Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis (Fin f) Bit (LinearMap.ker J.mulVecLin))
    (hKA : fixed.leftKernel = fun u => (KA u).val) (hKB : fixed.rightKernel = fun v => (KB v).val)
    (P : SystematicNativePivot (familyLabels fixed.seedMatrix t k₁ m) H)
    (Q : SystematicNativePivot (familyLabels fixed.seedMatrix t k₁ m).reverseTranslations J)
    (hL : fixed.left.localData = ofPivot P) (hR : fixed.right.localData = ofPivot Q)
    (hNL : fixed.left.normalizer * ((H.submatrix id (familyLabels fixed.seedMatrix t k₁ m).inverse) *
      P.localChange.val.submatrix id P.second) = 1)
    (hNR : fixed.right.normalizer * ((J.submatrix id (familyLabels fixed.seedMatrix t k₁ m).inverse) *
      Q.localChange.val.submatrix id Q.second) = 1)
    (hCL : ∀ x, CNOT.run fixed.left.localGates x = (P.localChange⁻¹).val.mulVec x)
    (hCR : ∀ x, CNOT.run fixed.right.localGates x = Q.localChange.val.mulVec x) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let _ : DecidableEq G := Classical.decEq _
    let L := familyLabels fixed.seedMatrix t k₁ m
    let output := compile fixed t
    ∃ decode : fixed.address t ≃ G,
      MatchesChecks decode output.xChecks (parityCheckRow (nativeXChecks L L H J KB)) ∧
      MatchesChecks decode output.zChecks (parityCheckRow (nativeZChecks L L H J KA)) ∧
      MatchesNormalizer P Q decode output.gates := by
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let : DecidableEq G := Classical.decEq _
  let L := familyLabels fixed.seedMatrix t k₁ m
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let addresses := extensionOrdinal table.size t
  let mul := multiplyExtension table
  let inv := invertExtension table
  let gen := familyGeneratorAddress fixed.seedOrder t table k₁ m
  let labels := fixed.labelOrder
  let rows := Equiv.refl (Fin r)
  let fibers := finProdFinEquiv.symm.trans (labels.prodCongr addresses)
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let j := familyPeriodExponent t r
  obtain ⟨decode, hm, hi, hd⟩ := family_addresses_of_matrix fixed.seedOrder t fixed.seedMatrix k₁ m
  have hmul (x y : fixed.address t) : decode (mul x y) = decode x * decode y := hm x y
  have hinv (x : fixed.address t) : decode (inv x) = (decode x)⁻¹ := hi x
  have hgen (a : NativeLabel k₀ k₁ m) : decode (gen a) = L.generator a := hd a
  have hrev (a : NativeLabel k₀ k₁ m) : decode ((inv ∘ gen) a) = L.reverseTranslations.generator a :=
    (hinv (gen a)).trans (congrArg Inv.inv (hgen a))
  have hG : IsPGroup 2 G :=
    cayleyEdgeExtension_isPGroup _ _ (isPGroup_fin_succ 2 t)
  have hperiod : inversePeriodBound G (Fintype.card (Fin r)) (2 ^ j) := by
    simpa only [Fintype.card_fin] using family_inversePeriodBound t (Matrix.toLin' fixed.seedMatrix) r
  have hH : fixed.left.localData.check = H :=
    congrArg NativeEncoderCompilation.LocalInverseData.check hL
  have hJ : fixed.right.localData.check = J :=
    congrArg NativeEncoderCompilation.LocalInverseData.check hR
  refine ⟨decode, ?_, ?_, ?_⟩
  · change MatchesChecks decode
      (OrderedNativeChecks.emitX mul gen gen L.inverse L.inverse labels labels rows
        (Equiv.refl (Fin f)) addresses fixed.left.localData.check fixed.rightKernel)
        (parityCheckRow (nativeXChecks L L H J KB))
    rw [hH, hKB]
    exact OrderedNativeChecks.emitX_spec mul gen gen labels labels L L decode hmul hgen hgen H J KB
      rows (Equiv.refl (Fin f)) addresses
  · change MatchesChecks decode
      (OrderedNativeChecks.emitZ mul gen gen L.inverse L.inverse labels labels (Equiv.refl (Fin e))
        rows addresses fixed.leftKernel fixed.right.localData.check)
        (parityCheckRow (nativeZChecks L L H J KA))
    rw [hJ, hKA]
    exact OrderedNativeChecks.emitZ_spec mul gen gen labels labels L L decode hmul hgen hgen H J KA
      (Equiv.refl (Fin e)) rows addresses
  · exact NativeEncoderCompilation.emitFromLocal_spec P Q addresses mul inv j j fibers fibers
      fixed.pairOrder pair fixed.pairOrder pair fixed.left.localGates fixed.right.localGates
      fixed.left.localData fixed.right.localData (fixed.left.listing labels rows gen)
      (fixed.right.listing labels rows (inv ∘ gen)) decode hL hR hgen hrev hNL hNR hmul hinv hG
      hperiod hperiod hCL hCR

end

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
