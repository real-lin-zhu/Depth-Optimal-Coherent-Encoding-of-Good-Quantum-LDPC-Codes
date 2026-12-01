import QLDPCEncoding.CongruenceExtensionGeneratorWork
import QLDPCEncoding.CongruenceFormulaWork
import QLDPCEncoding.CongruencePreparationWork

/-!
# Using the counted generator tables in the compiler

Build the seed addresses once. The same ordered values supply the seed
check rows and the extension labels. The complete extension table is
then the generator lookup used by the original check and gate scans.
Both stages use the same prepared address formulas.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open PackedArithmetic

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

private abbrev SeedLabel (k₀ : ℕ) := AmplifiedSeedLabel SLThreeLazyLabel k₀
private abbrev SeedRows (k₀ : ℕ) := 64 * Fintype.card SLThreeLazyLabel ^ (2 ^ k₀)

def seedGeneratorTable (t : ℕ) : Counted (SeedLabel k₀ → Ordinal t) :=
  Counted.cacheOfFnWithWork fixed.seedOrder (amplifiedSeedAddressWithWork t k₀)

theorem seedGeneratorTable_value (t : ℕ) :
    (seedGeneratorTable fixed t).value = amplifiedSeedAddress t k₀ := by
  simp only [seedGeneratorTable, Counted.cacheOfFnWithWork_value, amplifiedSeedAddressWithWork_value]

/-- Constant for preparing the amplified seed addresses in their stored order. -/
def seedGeneratorConstant : ℕ :=
  (fixed.seedCount + 1) * (amplifiedSeedWorkConstant k₀ + Counted.tableControlWork fixed.seedCount)

theorem seedGeneratorTable_work_le (t : ℕ) :
    (seedGeneratorTable fixed t).work ≤ seedGeneratorConstant fixed * (2 ^ (8 * t)) ^ 3 := by
  let a := fixed.seedCount
  let h := 2 ^ (8 * t)
  have hp : 0 < h ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
  calc
    _ ≤ (a + 1) * (amplifiedSeedWorkConstant k₀ * h ^ 3 + Counted.tableControlWork a) :=
      Counted.cacheOfFnWithWork_work_le fixed.seedOrder (amplifiedSeedAddressWithWork t k₀) _
        (amplifiedSeedAddressWithWork_polynomial t k₀)
    _ ≤ (a + 1) * (amplifiedSeedWorkConstant k₀ * h ^ 3 + Counted.tableControlWork a * h ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _)
    _ = _ := by
      change _ = (a + 1) * (amplifiedSeedWorkConstant k₀ + Counted.tableControlWork a) * h ^ 3
      ring

def prepareUsingSeedGenerators (t : ℕ) (s : SeedLabel k₀ → Ordinal t) :
    Counted (PreparedSeed fixed.seedCount t) :=
  let P : Matrix (Fin (SeedRows k₀)) (Fin fixed.seedCount) Bit := fixed.seedMatrix.submatrix id fixed.seedOrder
  prepareSeedWithWork (s ∘ fixed.seedOrder) P

theorem prepareUsingSeedGenerators_ref (t : ℕ) :
    prepareUsingSeedGenerators fixed t (amplifiedSeedAddress t k₀) = prepareFamilyWithWork fixed t := by
  simp only [prepareUsingSeedGenerators, prepareFamilyWithWork, cacheInOrder_eq]

private def referencePreparation (t : ℕ) : PreparedSeed fixed.seedCount t :=
  let data := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  ⟨data, buildTables data⟩

private def generateAndCompileUsing (t : ℕ) (prepared : PreparedSeed fixed.seedCount t)
    (s : SeedLabel k₀ → Ordinal t) (formulas : AddressFormulas prepared.basis.size t) :
    Counted (CompilationWithSeed fixed t) :=
  let mul := evaluatePreparedFromBitsWithWork prepared.tables formulas.multiply
  let inv := evaluatePreparedFromBitsWithWork prepared.tables formulas.invert
  let gen := Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder prepared.basis s
    mul (fun x => inv x x)
  let output := compileUsingWithAddressWork fixed t prepared.basis mul (fun x => inv x x) gen.value
  ⟨⟨prepared.basis, output.value⟩, gen.work + output.work⟩

private def generateAndCompile (t : ℕ) (prepared : PreparedSeed fixed.seedCount t)
    (s : SeedLabel k₀ → Ordinal t) : Counted (CompilationWithSeed fixed t) :=
  let formulas := prepareAddressFormulasWithWork prepared.basis.size t
  let output := generateAndCompileUsing fixed t prepared s formulas.value
  ⟨output.value, formulas.work + output.work⟩

private def formulaWorkAtReference (t : ℕ) : ℕ :=
  (prepareAddressFormulasWithWork (referencePreparation fixed t).basis.size t).work

private def nativeGeneratorWorkAtReference (t : ℕ) : ℕ :=
  let prep := referencePreparation fixed t
  let mul := evaluateFromBitsWithWork prep.tables multiplyFormula
  let inv := evaluateFromBitsWithWork prep.tables invertFormula
  (Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder prep.basis (amplifiedSeedAddress t k₀)
    mul (fun x => inv x x)).work

private theorem generateAndCompile_ref (t : ℕ) :
    let output := generateAndCompile fixed t (referencePreparation fixed t) (amplifiedSeedAddress t k₀)
    output.value = (compileWithSeedWork fixed t).value ∧
      output.work = formulaWorkAtReference fixed t +
        (nativeGeneratorWorkAtReference fixed t + (compileWithAddressWork fixed t).work) := by
  let prep := referencePreparation fixed t
  let s := amplifiedSeedAddress t k₀
  let formulas := prepareAddressFormulasWithWork prep.basis.size t
  let mul := evaluateFromBitsWithWork prep.tables multiplyFormula
  let inv := evaluateFromBitsWithWork prep.tables invertFormula
  let gen := Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder prep.basis
    (amplifiedSeedAddress t k₀) mul (fun x => inv x x)
  have hm (x y : ExtensionAddress prep.basis.size t) :
      (mul x y).value = multiplyExtension prep.basis x y :=
    (evaluateFromBitsWithWork_multiply_value prep.tables x y).trans (multiplyFromBits_eq prep.basis x y)
  have hi (x : ExtensionAddress prep.basis.size t) : (inv x x).value = invertExtension prep.basis x :=
    (evaluateFromBitsWithWork_invert_value prep.tables x).trans (invertFromBits_eq prep.basis x)
  have hGen : gen.value = familyGeneratorAddress fixed.seedOrder t prep.basis k₁ m :=
    Ordered.generatorTableWithWork_value fixed.seedOrder fixed.labelOrder prep.basis _ mul _ hm hi
  have hOutput : compileUsingWithAddressWork fixed t prep.basis mul (fun x => inv x x) gen.value =
      compileWithAddressWork fixed t := by
    rw [hGen]
    simp only [prep, referencePreparation, compileWithAddressWork,
      compileUsingPreparedTablesWithAddressWork, cacheInOrder_eq, mul, inv]
  have hFormula : generateAndCompileUsing fixed t prep s formulas.value =
      generateAndCompileUsing fixed t prep s ⟨multiplyFormula, invertFormula⟩ :=
    congrArg (generateAndCompileUsing fixed t prep s) (prepareAddressFormulasWithWork_value _ _)
  constructor
  · change (generateAndCompileUsing fixed t prep s formulas.value).value = _
    rw [hFormula]
    simp only [generateAndCompileUsing, evaluatePreparedFromBitsWithWork_eq]
    change ⟨prep.basis, (compileUsingWithAddressWork fixed t prep.basis mul (fun x => inv x x) gen.value).value⟩ =
      (compileWithSeedWork fixed t).value
    rw [hOutput, compileWithAddressWork_value, compileWithSeedWork_value]
    rfl
  · change formulas.work + (generateAndCompileUsing fixed t prep s formulas.value).work = _
    rw [hFormula]
    simp only [generateAndCompileUsing, evaluatePreparedFromBitsWithWork_eq]
    change formulas.work + (gen.work +
      (compileUsingWithAddressWork fixed t prep.basis mul (fun x => inv x x) gen.value).work) =
      formulas.work + (gen.work + (compileWithAddressWork fixed t).work)
    rw [hOutput]

/-- Compile using the seed and extension generator addresses created by the counted routines. -/
def compileWithGeneratorWork (t : ℕ) : Counted (CompilationWithSeed fixed t) :=
  let s := seedGeneratorTable fixed t
  let prep := prepareUsingSeedGenerators fixed t s.value
  let result := generateAndCompile fixed t prep.value s.value
  ⟨result.value, s.work + prep.work + result.work⟩

private theorem compileWithGeneratorWork_reduce (t : ℕ) :
    let result := generateAndCompile fixed t (referencePreparation fixed t) (amplifiedSeedAddress t k₀)
    (compileWithGeneratorWork fixed t).value = result.value ∧
      (compileWithGeneratorWork fixed t).work =
        (seedGeneratorTable fixed t).work + (prepareFamilyWithWork fixed t).work + result.work := by
  let prep := prepareFamilyWithWork fixed t
  let s := amplifiedSeedAddress t k₀
  have hPrep : prep.value = referencePreparation fixed t := prepareFamilyWithWork_value fixed t
  simp only [compileWithGeneratorWork, seedGeneratorTable_value, prepareUsingSeedGenerators_ref]
  exact ⟨congrArg (fun p => (generateAndCompile fixed t p s).value) hPrep,
    congrArg (fun p => (seedGeneratorTable fixed t).work + prep.work +
      (generateAndCompile fixed t p s).work) hPrep⟩

theorem compileWithGeneratorWork_value (t : ℕ) :
    (compileWithGeneratorWork fixed t).value =
      ⟨familyBasisTable fixed.seedOrder t fixed.seedMatrix, compile fixed t⟩ :=
  (compileWithGeneratorWork_reduce fixed t).1.trans
    ((generateAndCompile_ref fixed t).1.trans (compileWithSeedWork_value fixed t))

theorem compileWithGeneratorWork_bitStreams (t : ℕ) :
    encodeOutput fixed (compileWithGeneratorWork fixed t).value.output = compileBitStreams fixed t := by
  rw [compileWithGeneratorWork_value, compileBitStreams_eq]

private abbrev nativeGeneratorConstant (fixed : FixedFamilyData k₀ k₁ m r e f) :=
  Ordered.generatorTableWorkConstant fixed.seedCount (2 * fixed.pairCount) k₁

private theorem nativeGeneratorWorkAtReference_le (t : ℕ) :
    nativeGeneratorWorkAtReference fixed t ≤ nativeGeneratorConstant fixed * (2 ^ (8 * t)) ^ 7 :=
  Ordered.generatorTableWithWork_polynomial fixed.seedOrder fixed.labelOrder
    (referencePreparation fixed t).basis (amplifiedSeedAddress t k₀)
    (referencePreparation fixed t).tables (BinaryKernelElimination.kernelColumns_size_le _)

private theorem formulaWorkAtReference_le (t : ℕ) :
    formulaWorkAtReference fixed t ≤ formulaPreparationConstant fixed.seedCount * (2 ^ (8 * t)) ^ 6 :=
  prepareAddressFormulasWithWork_polynomial (BinaryKernelElimination.kernelColumns_size_le _)

set_option maxHeartbeats 1200000 in
/-- Bound the listed preprocessing, complete address arithmetic, and binary output together. -/
theorem compileWithGeneratorWork_nearLinear :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let output := compileWithGeneratorWork fixed t
      output.work + (encodeOutput fixed output.value.output).bitCount ≤ C * n * (Nat.log 2 n) ^ 8 := by
  obtain ⟨C, hC⟩ := compile_address_work_and_output_bits_le fixed
  let S := seedGeneratorConstant fixed
  let P := familyPreparationConstant fixed
  let F := formulaPreparationConstant fixed.seedCount
  let E := nativeGeneratorConstant fixed
  refine ⟨S + P + F + E + C, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let h := 2 ^ (8 * t)
  have hn : 0 < n := Fintype.card_pos
  have hh : h ≤ L := seed_order_le_log_block fixed t
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le hh
  have scale (d i : ℕ) (hi : i ≤ 8) : d * L ^ i ≤ d * n * L ^ 8 :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hn) (Nat.pow_le_pow_right hL hi)
  have hs : (seedGeneratorTable fixed t).work ≤ S * n * L ^ 8 :=
    (seedGeneratorTable_work_le fixed t).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 3)).trans (scale S 3 (by decide)))
  have hp : (prepareFamilyWithWork fixed t).work ≤ P * n * L ^ 8 :=
    (prepareFamilyWithWork_polylog fixed t).trans (scale P 5 (by decide))
  have hf : formulaWorkAtReference fixed t ≤ F * n * L ^ 8 :=
    (formulaWorkAtReference_le fixed t).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 6)).trans (scale F 6 (by decide)))
  have he : nativeGeneratorWorkAtReference fixed t ≤ E * n * L ^ 8 :=
    (nativeGeneratorWorkAtReference_le fixed t).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 7)).trans (scale E 7 (by decide)))
  change (compileWithGeneratorWork fixed t).work +
    (encodeOutput fixed (compileWithGeneratorWork fixed t).value.output).bitCount ≤ (S + P + F + E + C) * n * L ^ 8
  rw [(compileWithGeneratorWork_reduce fixed t).2, (generateAndCompile_ref fixed t).2,
    compileWithGeneratorWork_bitStreams]
  calc
    _ = (seedGeneratorTable fixed t).work + (prepareFamilyWithWork fixed t).work +
        formulaWorkAtReference fixed t +
        nativeGeneratorWorkAtReference fixed t +
        ((compileWithAddressWork fixed t).work + (compileBitStreams fixed t).bitCount) := by
      simp only [Nat.add_assoc]
    _ ≤ S * n * L ^ 8 + P * n * L ^ 8 + F * n * L ^ 8 + E * n * L ^ 8 + C * n * L ^ 8 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs hp) hf) he) (hC t)
    _ = _ := by ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
