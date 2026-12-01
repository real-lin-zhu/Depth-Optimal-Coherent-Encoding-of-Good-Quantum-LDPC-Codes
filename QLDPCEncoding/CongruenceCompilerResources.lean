import QLDPCEncoding.CongruenceFamilyCompilation
import QLDPCEncoding.NativeCompilerResources

/-!
# Sizes of the check and circuit lists at a congruence level

The bounds count the lists produced by the level compiler. Each row has
one local pair of indices and one group address. The two inverse schedules
use the computed dyadic period.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open NativeEncoderCompilation (translationLayerBound)

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

set_option maxHeartbeats 1000000 in
theorem compile_bounds (t : ℕ) :
    let output := compile fixed t
    let g := 2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t)
    let degree := 2 * fixed.pairCount
    let period := 2 ^ familyPeriodExponent t r
    let l := translationLayerBound degree r fixed.left.inputCount period
    let s := translationLayerBound degree r fixed.right.inputCount period
    output.xChecks.length = 2 * (r * (f * g)) ∧
      output.zChecks.length = 2 * (e * (r * g)) ∧
      output.gates.1.length ≤ degree * degree * g ∧
      output.gates.2.length ≤ 2 * (l + 2) + fixed.left.localGates.length +
        2 * (s + 2) + fixed.right.localGates.length ∧
      output.gates.2.flatten.length ≤ degree * (g * (l + 2 * r)) +
        (degree * g) * fixed.left.localGates.length + degree * (g * (s + 2 * r)) +
        (degree * g) * fixed.right.localGates.length := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let addresses := extensionOrdinal table.size t
  let mul := multiplyExtension table
  let inv := invertExtension table
  let gen := familyGeneratorAddress fixed.seedOrder t table k₁ m
  let labels := fixed.labelOrder
  let flip := fun p : NativeLabel k₀ k₁ m => (!p.1, p.2)
  let rows := Equiv.refl (Fin r)
  let fibers := finProdFinEquiv.symm.trans (labels.prodCongr addresses)
  let pair := Equiv.prodComm (NativePair k₀ k₁ m) Bool
  let j := familyPeriodExponent t r
  refine ⟨?_, ?_, NativeEncoderCompilation.emitFromLocal_bounds fixed.left.localData fixed.right.localData
    (fixed.left.listing labels rows gen) (fixed.right.listing labels rows (inv ∘ gen))
    addresses mul inv j j fibers fibers fixed.pairOrder pair fixed.pairOrder pair
    fixed.left.localGates fixed.right.localGates⟩
  · exact OrderedNativeChecks.length_emitRows mul gen gen flip flip labels labels
      (OrderedNativeChecks.checkOrder rows (Equiv.refl (Fin f)) addresses) (fun h => (h, h))
      fixed.left.localData.check fixed.rightKernel
  · exact OrderedNativeChecks.length_emitRows mul gen gen flip flip labels labels
      (OrderedNativeChecks.checkOrder (Equiv.refl (Fin e)) rows addresses) (fun h => (!h, h))
      fixed.leftKernel fixed.right.localData.check

theorem compile_group_card (t : ℕ) :
    Nat.card (familyGroup fixed.seedMatrix t) =
      2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t) := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  obtain ⟨decode, _, _, _⟩ := family_addresses_of_matrix fixed.seedOrder t fixed.seedMatrix 0 0
  exact (Nat.card_congr ((extensionOrdinal table.size t).trans decode).symm).trans (Nat.card_fin _)

theorem compile_block_card (t : ℕ) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    Fintype.card (Face A A G) = (2 * fixed.pairCount) * (2 * fixed.pairCount) *
      2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t) := by
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  have hg : Fintype.card G = 2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t) :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans (compile_group_card fixed t)
  have hd : Fintype.card A = 2 * fixed.pairCount := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr fixed.labelOrder).symm
  change Fintype.card (Face A A G) = _
  simp only [Fintype.card_prod, hd, hg, ← Nat.mul_assoc]

private theorem scale_translation_bound (labels rows inputs period h : ℕ) (hh : 0 < h) :
    translationLayerBound labels rows inputs (period * h) ≤
      translationLayerBound labels rows inputs period * h := by
  unfold translationLayerBound
  rw [Nat.add_mul, show 4 * (period * h) * (rows * rows * labels) =
    (4 * period * (rows * rows * labels)) * h by ring]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hh) _

theorem seed_order_le_log_address_count (t : ℕ) :
    2 ^ (8 * t) ≤ Nat.log 2 (2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t)) := by
  let s := seedGenerators t k₀
  let P := Matrix.toLin' fixed.seedMatrix
  have hRows : 2 * Fintype.card (AmplifiedSeedCheck SLThreeLazyLabel k₀) <
      Fintype.card (AmplifiedSeedLabel SLThreeLazyLabel k₀) := by
    rw [show Fintype.card (AmplifiedSeedCheck SLThreeLazyLabel k₀) =
      64 * Fintype.card SLThreeLazyLabel ^ (2 ^ k₀) from Fintype.card_fin _,
      card_pairedPowerLabels (I := SLThreeLazyLabel) k₀ 95, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos Fintype.card_pos)
  have hlog := (cayleyEdgeExtension_log_index s P hRows).1
  have hq : Nat.card (CayleyEdgeExtension s P ⧸ cayleyEdgeKernel s P) = 2 ^ (8 * t) :=
    (Nat.card_congr (cayleyEdgeExtension_quotient s P).toEquiv).trans (card_group_fin_succ 2 t)
  have hg : Nat.card (CayleyEdgeExtension s P) =
    2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t) :=
    compile_group_card fixed t
  change Nat.card (CayleyEdgeExtension s P ⧸ cayleyEdgeKernel s P) ≤
    Nat.log 2 (Nat.card (CayleyEdgeExtension s P)) at hlog
  rw [hq, hg] at hlog
  exact hlog

set_option maxHeartbeats 1000000 in
/-- At fixed local data the actual circuit lists have logarithmic depth
and at most a constant times the block size times its logarithm gates. -/
theorem compile_logarithmic_resources :
    ∃ depthConstant gateConstant : ℕ, ∀ t : ℕ,
      let g := 2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t)
      let n := (2 * fixed.pairCount) * (2 * fixed.pairCount) * g
      let gates := (compile fixed t).gates
      1 + gates.2.length ≤ depthConstant * Nat.log 2 n ∧
        gates.1.length + gates.2.flatten.length ≤ gateConstant * n * Nat.log 2 n := by
  let d := 2 * fixed.pairCount
  let c := 2 ^ Nat.clog 2 (2 * r)
  let u := translationLayerBound d r fixed.left.inputCount c
  let v := translationLayerBound d r fixed.right.inputCount c
  let mL := fixed.left.localGates.length
  let mR := fixed.right.localGates.length
  let depth := 1 + (2 * (u + 2) + mL + 2 * (v + 2) + mR)
  let size := d * d + (d * (u + 2 * r) + d * mL + d * (v + 2 * r) + d * mR)
  refine ⟨depth, size, ?_⟩
  intro t
  let h := 2 ^ (8 * t)
  let g := 2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t)
  let n := d * d * g
  let out := (compile fixed t).gates
  let l := translationLayerBound d r fixed.left.inputCount (2 ^ familyPeriodExponent t r)
  let s := translationLayerBound d r fixed.right.inputCount (2 ^ familyPeriodExponent t r)
  have hh : 0 < h := Nat.pow_pos (by decide : 0 < 2)
  have hperiod : 2 ^ familyPeriodExponent t r = c * h := pow_add ..
  have hL : l ≤ u * h := by
    unfold l
    rw [hperiod]
    exact scale_translation_bound _ _ _ _ _ hh
  have hR : s ≤ v * h := by
    unfold s
    rw [hperiod]
    exact scale_translation_bound _ _ _ _ _ hh
  have ha (x : ℕ) : x ≤ x * h := Nat.le_mul_of_pos_right x hh
  have hL' (x : ℕ) : l + x ≤ (u + x) * h := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hL (ha x)
  have hR' (x : ℕ) : s + x ≤ (v + x) * h := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hR (ha x)
  have hD : 0 < d := by
    have hc := Fintype.card_congr fixed.labelOrder
    rw [Fintype.card_fin] at hc
    change 0 < 2 * fixed.pairCount
    rw [hc]
    exact Fintype.card_pos
  have hg : g ≤ n := Nat.le_mul_of_pos_left g (Nat.mul_pos hD hD)
  have hLog : h ≤ Nat.log 2 n := (seed_order_le_log_address_count fixed t).trans (Nat.log_monotone hg)
  obtain ⟨_, _, hH, hC, hG⟩ := compile_bounds fixed t
  have hDepth : 1 + out.2.length ≤ depth * h := calc
    _ ≤ 1 + (2 * (l + 2) + mL + 2 * (s + 2) + mR) := Nat.add_le_add_left hC 1
    _ ≤ 1 * h + (2 * ((u + 2) * h) + mL * h + 2 * ((v + 2) * h) + mR * h) := by
      exact Nat.add_le_add (ha 1) (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (hL' 2)) (ha mL))
          (Nat.mul_le_mul_left 2 (hR' 2))) (ha mR))
    _ = _ := by dsimp only [depth]; ring
  have hSize : out.1.length + out.2.flatten.length ≤ size * g * h := calc
    _ ≤ d * d * g + (d * (g * (l + 2 * r)) + (d * g) * mL +
        d * (g * (s + 2 * r)) + (d * g) * mR) := Nat.add_le_add hH hG
    _ ≤ (d * d * g) * h + (d * (g * ((u + 2 * r) * h)) + ((d * g) * mL) * h +
        d * (g * ((v + 2 * r) * h)) + ((d * g) * mR) * h) := by
      exact Nat.add_le_add (ha _) (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left d (Nat.mul_le_mul_left g (hL' (2 * r))))
          (ha _)) (Nat.mul_le_mul_left d (Nat.mul_le_mul_left g (hR' (2 * r))))) (ha _))
    _ = _ := by dsimp only [size]; ring
  exact ⟨hDepth.trans (Nat.mul_le_mul_left _ hLog),
    hSize.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg) hLog)⟩

def HasLogarithmicCompilationResources : Prop :=
  ∃ depthConstant gateConstant : ℕ, ∀ t : ℕ,
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    let n := Fintype.card (Face A A G)
    let gates := (compile fixed t).gates
    1 + gates.2.length ≤ depthConstant * Nat.log 2 n ∧
      gates.1.length + gates.2.flatten.length ≤ gateConstant * n * Nat.log 2 n

theorem hasLogarithmicCompilationResources : HasLogarithmicCompilationResources fixed := by
  obtain ⟨depth, size, h⟩ := compile_logarithmic_resources fixed
  refine ⟨depth, size, fun t => ?_⟩
  dsimp only
  rw [compile_block_card]
  exact h t

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
