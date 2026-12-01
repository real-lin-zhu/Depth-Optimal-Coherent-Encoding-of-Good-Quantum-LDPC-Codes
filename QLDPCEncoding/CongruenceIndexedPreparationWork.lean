import QLDPCEncoding.CongruenceIndexedCompiler

/-!
# Preparation and query work

Combine the counted seed and extension tables, packed formulas,
sparse descriptors, and the selected incidence or gate.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination PackedArithmetic

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

set_option maxHeartbeats 1400000 in
theorem compileIndexedWithWork_preparation_polylog :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      (compileIndexedWithWork fixed t).work ≤ C * (Nat.log 2 n) ^ 7 := by
  obtain ⟨D, hD⟩ := compileIndexedUsing_preparation_work_le fixed
  let a := fixed.seedCount
  let d := 2 * fixed.pairCount
  let S := seedGeneratorConstant fixed
  let P := familyPreparationConstant fixed
  let F := formulaPreparationConstant a
  let E := Ordered.generatorTableWorkConstant a d k₁
  let B := memoryOperationConstant a
  let R := (d + 1) * (B + Counted.tableControlWork d)
  refine ⟨S + P + F + E + (R + D), fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let h := 2 ^ (8 * t)
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let bits := buildTables table
  let mul := evaluateFromBitsWithWork bits multiplyFormula
  let inv (x : ExtensionAddress table.size t) := evaluateFromBitsWithWork bits invertFormula x x
  let gen := Ordered.generatorTableWithWork fixed.seedOrder fixed.labelOrder table
    (amplifiedSeedAddress t k₀) mul inv
  have hLog : h ≤ L := seed_order_le_log_block fixed t
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le hLog
  have hScale (c i : ℕ) (hi : i ≤ 7) : c * h ^ i ≤ c * L ^ 7 :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hLog i).trans (Nat.pow_le_pow_right hL hi))
  have hsize : table.size ≤ a * h := kernelColumns_size_le _
  have hSeed : (seedGeneratorTable fixed t).work ≤ S * h ^ 3 := seedGeneratorTable_work_le fixed t
  have hPrep : (prepareFamilyWithWork fixed t).work ≤ P * L ^ 7 :=
    (prepareFamilyWithWork_polylog fixed t).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide : 5 ≤ 7)))
  have hFormula : (prepareAddressFormulasWithWork table.size t).work ≤ F * h ^ 6 :=
    prepareAddressFormulasWithWork_polynomial hsize
  have hGen : gen.work ≤ E * h ^ 7 :=
    Ordered.generatorTableWithWork_polynomial fixed.seedOrder fixed.labelOrder table
      (amplifiedSeedAddress t k₀) bits hsize
  have hInv (x : ExtensionAddress table.size t) : (inv x).work ≤ B * h ^ 7 := by
    rw [show (inv x).work = memoryOperationWork bits x x invertFormula from evaluateFromBitsWithWork_work ..]
    exact (memoryOperationWork_polynomial hsize bits x x).2
  have hControl : Counted.tableControlWork d ≤ Counted.tableControlWork d * h ^ 7 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hAssembly : (compileIndexedUsing fixed t table mul inv gen.value).work ≤ (R + D) * L ^ 7 := calc
    _ ≤ (d + 1) * (B * h ^ 7 + Counted.tableControlWork d) + D * h ^ 3 :=
      hD t table mul inv gen.value _ hsize hInv
    _ ≤ (d + 1) * (B * h ^ 7 + Counted.tableControlWork d * h ^ 7) + D * h ^ 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hControl _)) _
    _ = R * h ^ 7 + D * h ^ 3 := by dsimp only [R]; ring
    _ ≤ R * L ^ 7 + D * L ^ 7 := Nat.add_le_add (hScale R 7 (by decide)) (hScale D 3 (by decide))
    _ = _ := by rw [Nat.add_mul]
  change (compileIndexedWithWork fixed t).work ≤ (S + P + F + E + (R + D)) * L ^ 7
  rw [compileIndexedWithWork_work]
  calc
    _ ≤ S * L ^ 7 + (P * L ^ 7 + (F * L ^ 7 + (E * L ^ 7 + (R + D) * L ^ 7))) :=
      Nat.add_le_add (hSeed.trans (hScale S 3 (by decide)))
        (Nat.add_le_add hPrep (Nat.add_le_add (hFormula.trans (hScale F 6 (by decide)))
          (Nat.add_le_add (hGen.trans (hScale E 7 (by decide))) hAssembly)))
    _ = _ := by ring

/-- The counted bound includes level preparation and one selected entry. -/
theorem compileIndexedWithWork_query_with_preparation :
    ∃ C : ℕ, ∀ t row slot site layer gate : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let ready := compileIndexedWithWork fixed t
      let output := ready.value.output
      ready.work + (CompilationEntries.readIncidence output.xChecks row slot).work ≤ C * (Nat.log 2 n) ^ 7 ∧
        ready.work + (CompilationEntries.readIncidence output.zChecks row slot).work ≤ C * (Nat.log 2 n) ^ 7 ∧
        ready.work + (output.hadamards.read site).work ≤ C * (Nat.log 2 n) ^ 7 ∧
        ready.work + (output.readCNOT layer gate).work ≤ C * (Nat.log 2 n) ^ 7 := by
  obtain ⟨P, hP⟩ := compileIndexedWithWork_preparation_polylog fixed
  obtain ⟨Q, hQ⟩ := compileIndexedWithWork_query_polylog fixed
  refine ⟨P + Q, fun t row slot site layer gate => ?_⟩
  obtain ⟨hx, hz, hh, hc⟩ := hQ t row slot site layer gate
  dsimp only
  rw [Nat.add_mul]
  exact ⟨Nat.add_le_add (hP t) hx, Nat.add_le_add (hP t) hz,
    Nat.add_le_add (hP t) hh, Nat.add_le_add (hP t) hc⟩

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
