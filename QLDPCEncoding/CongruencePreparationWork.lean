import QLDPCEncoding.CongruenceBasisWork
import QLDPCEncoding.CongruenceOutputBits
import QLDPCEncoding.CongruenceTableWork

/-!
# Combining seed preparation with congruence compilation

The prepared data contains the ordered seed basis and the four packed
arithmetic tables. The same basis determines the packed address type
used by the compiler.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination PackedArithmetic

structure PreparedSeed (a t : ℕ) where
  basis : State (a * 2 ^ (8 * t))
  tables : Tables basis.size t

variable {a c t : ℕ}

def prepareSeedWithWork (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    Counted (PreparedSeed a t) := do
  let sizes ← SeedSizes.prepareWithWork a t
  let data ← basisUsingSizesWithWork sizes s P
  let tables ← buildTablesUsingSizesWithWork sizes data
  pure ⟨data, tables⟩

theorem prepareSeedWithWork_value (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (prepareSeedWithWork s P).value = ⟨basisTable s P, buildTables (basisTable s P)⟩ := by
  simpa only [prepareSeedWithWork, Counted.bind_value, Counted.pure_value, buildTablesUsingSizesWithWork_value] using
    congrArg (fun data => (⟨data, buildTables data⟩ : PreparedSeed a t))
      (basisUsingSizesWithWork_value (SeedSizes.prepareWithWork a t).value s P)

theorem prepareSeedWithWork_polynomial (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    (prepareSeedWithWork s P).work ≤ (basisWorkConstant a c + tableWorkConstant a) * (2 ^ (8 * t)) ^ 5 := by
  let h := 2 ^ (8 * t)
  let sizes := SeedSizes.prepareWithWork a t
  let data := (basisUsingSizesWithWork sizes.value s P).value
  have hsize : data.size ≤ a * h := by
    rw [show data = basisTable s P from basisUsingSizesWithWork_value sizes.value s P]
    exact kernelColumns_size_le _
  have hs : sizes.work ≤ SeedSizes.workConstant a * h ^ 5 :=
    (SeedSizes.prepareWithWork_polynomial a t).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)))
  have hb := basisUsingSizesWithWork_polynomial sizes.value s P
  have ht := buildTablesUsingSizesWithWork_polynomial sizes.value data hsize
  simpa only [prepareSeedWithWork, Counted.bind_work, Counted.pure_work, Nat.add_zero, basisWorkConstant,
    Nat.add_mul, Nat.add_assoc] using Nat.add_le_add hs (Nat.add_le_add hb ht)

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

private abbrev seedRows (k₀ : ℕ) := 64 * Fintype.card SLThreeLazyLabel ^ (2 ^ k₀)

def prepareFamilyWithWork (t : ℕ) : Counted (PreparedSeed fixed.seedCount t) :=
  let s := cacheInOrder (Equiv.refl (Fin fixed.seedCount)) (amplifiedSeedAddress t k₀ ∘ fixed.seedOrder)
  let P : Matrix (Fin (seedRows k₀)) (Fin fixed.seedCount) Bit := fixed.seedMatrix.submatrix id fixed.seedOrder
  prepareSeedWithWork s P

theorem prepareFamilyWithWork_value (t : ℕ) :
    let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
    (prepareFamilyWithWork fixed t).value = ⟨table, buildTables table⟩ := by
  simp only [prepareFamilyWithWork, cacheInOrder_eq, prepareSeedWithWork_value]
  rfl

def familyPreparationConstant : ℕ := basisWorkConstant fixed.seedCount (seedRows k₀) + tableWorkConstant fixed.seedCount

theorem prepareFamilyWithWork_polylog (t : ℕ) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    let n := Fintype.card (Face A A G)
    (prepareFamilyWithWork fixed t).work ≤ familyPreparationConstant fixed * (Nat.log 2 n) ^ 5 := by
  exact (prepareSeedWithWork_polynomial _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (seed_order_le_log_block fixed t) 5))

structure CompilationWithSeed (t : ℕ) where
  seed : State (fixed.seedCount * 2 ^ (8 * t))
  output : CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress seed.size t) r e f

/-- Generate the output using the tables produced by the counted seed preparation. -/
def compileWithSeedWork (t : ℕ) : Counted (CompilationWithSeed fixed t) := do
  let prepared ← prepareFamilyWithWork fixed t
  let output ← compileUsingPreparedTablesWithAddressWork fixed t prepared.basis prepared.tables
  pure ⟨prepared.basis, output⟩

theorem compileWithSeedWork_value (t : ℕ) :
    (compileWithSeedWork fixed t).value =
      ⟨familyBasisTable fixed.seedOrder t fixed.seedMatrix, compile fixed t⟩ := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let compileFrom (p : PreparedSeed fixed.seedCount t) : CompilationWithSeed fixed t :=
    ⟨p.basis, (compileUsingPreparedTablesWithAddressWork fixed t p.basis p.tables).value⟩
  calc
    _ = compileFrom (prepareFamilyWithWork fixed t).value := rfl
    _ = compileFrom ⟨table, buildTables table⟩ := congrArg compileFrom (prepareFamilyWithWork_value fixed t)
    _ = _ := congrArg (CompilationWithSeed.mk table) (compileWithAddressWork_value fixed t)

theorem compileWithSeedWork_work (t : ℕ) :
    (compileWithSeedWork fixed t).work = (prepareFamilyWithWork fixed t).work +
      (compileWithAddressWork fixed t).work := by
  let prep := prepareFamilyWithWork fixed t
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let workFrom (p : PreparedSeed fixed.seedCount t) :=
    (compileUsingPreparedTablesWithAddressWork fixed t p.basis p.tables).work
  have hp : workFrom prep.value = workFrom ⟨table, buildTables table⟩ :=
    congrArg workFrom (prepareFamilyWithWork_value fixed t)
  calc
    _ = prep.work + workFrom prep.value := rfl
    _ = prep.work + workFrom ⟨table, buildTables table⟩ := congrArg (prep.work + ·) hp
    _ = _ := rfl

theorem compileWithSeedWork_bitStreams (t : ℕ) :
    encodeOutput fixed (compileWithSeedWork fixed t).value.output = compileBitStreams fixed t := by
  rw [compileWithSeedWork_value, compileBitStreams_eq]

set_option maxHeartbeats 1200000 in
/-- Bound the counted seed preparation, address arithmetic and output bits together. -/
theorem compileWithSeedWork_nearLinear :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let output := compileWithSeedWork fixed t
      output.work + (encodeOutput fixed output.value.output).bitCount ≤ C * n * (Nat.log 2 n) ^ 8 := by
  obtain ⟨C, hc⟩ := compile_address_work_and_output_bits_le fixed
  let P := familyPreparationConstant fixed
  refine ⟨P + C, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  have hn : 0 < n := Fintype.card_pos
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hp : (prepareFamilyWithWork fixed t).work ≤ P * n * L ^ 8 :=
    (prepareFamilyWithWork_polylog fixed t).trans
      (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hn) (Nat.pow_le_pow_right hL (by decide)))
  change (compileWithSeedWork fixed t).work +
    (encodeOutput fixed (compileWithSeedWork fixed t).value.output).bitCount ≤ (P + C) * n * L ^ 8
  rw [compileWithSeedWork_work, compileWithSeedWork_bitStreams, Nat.add_assoc]
  exact (Nat.add_le_add hp (hc t)).trans_eq (by ring)

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
