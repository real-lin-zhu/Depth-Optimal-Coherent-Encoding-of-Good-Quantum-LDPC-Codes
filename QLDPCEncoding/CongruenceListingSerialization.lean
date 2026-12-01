import QLDPCEncoding.CongruenceQuerySerialization

/-!
# Counted serialization of the complete congruence listing

The same field writers serve the indexed replies and the full check and
gate streams. The framing passes include the nested support and layer lists.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BitListing BinaryKernelElimination

private def writeCheckWithWork {I Q : Type} (index : I → Counted (List Bool)) (site : Q → Counted (List Bool))
    (row : (Bool × I) × List Q) : Counted (List Bool) :=
  let label := index row.1.2
  let header := ⟨row.1.1 :: label.value, label.work + 1⟩
  concatWithWork header (BitListing.listWithWork site row.2)

private theorem writeCheckWithWork_value {I Q : Type} (index : I → Counted (List Bool))
    (site : Q → Counted (List Bool)) (row : (Bool × I) × List Q) :
    (writeCheckWithWork index site row).value =
      pair (pair (fun b => [b]) (fun x => (index x).value)) (list (fun q => (site q).value)) row := by
  simp only [writeCheckWithWork, concatWithWork_value, BitListing.listWithWork_value, pair, List.singleton_append]

private def writeChecksWithWork {I Q : Type} (index : I → Counted (List Bool)) (site : Q → Counted (List Bool))
    (rows : List ((Bool × I) × List Q)) : Counted (List Bool) :=
  BitListing.listWithWork (writeCheckWithWork index site) rows

private theorem writeChecksWithWork_value {I Q : Type} (index : I → Counted (List Bool))
    (site : Q → Counted (List Bool)) (rows : List ((Bool × I) × List Q)) :
    (writeChecksWithWork index site rows).value =
      list (pair (pair (fun b => [b]) (fun x => (index x).value)) (list (fun q => (site q).value))) rows := by
  simp only [writeChecksWithWork, BitListing.listWithWork_value, writeCheckWithWork_value]

private theorem writeChecksWithWork_work_le {I Q : Type} (index : I → Counted (List Bool))
    (site : Q → Counted (List Bool)) (rows : List ((Bool × I) × List Q)) (C : ℕ)
    (hi : ∀ x, (index x).work ≤ C * ((index x).value.length + 1))
    (hs : ∀ p, (site p).work ≤ C * ((site p).value.length + 1)) :
    (writeChecksWithWork index site rows).work ≤ (2 * C + 32) * (writeChecksWithWork index site rows).value.length := by
  have hRow (row : (Bool × I) × List Q) : (writeCheckWithWork index site row).work ≤
      (2 * (C + 8) + 8) * ((writeCheckWithWork index site row).value.length + 1) := by
    let label := index row.1.2
    let header : Counted (List Bool) := ⟨row.1.1 :: label.value, label.work + 1⟩
    let support := BitListing.listWithWork site row.2
    have hHeader : header.work ≤ (C + 8) * (header.value.length + 1) := calc
      _ ≤ C * (label.value.length + 1) + 1 := Nat.add_le_add_right (hi row.1.2) _
      _ ≤ _ := by
        simp only [header, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
    have hSupport : support.work ≤ (C + 8) * (support.value.length + 1) :=
      (BitListing.listWithWork_work_le site row.2 C (fun p _ => hs p)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
    exact concatWithWork_work_le header support _ hHeader hSupport
  have hCoef : 2 * (C + 8) + 8 + 8 = 2 * C + 32 := by omega
  simpa only [writeChecksWithWork, hCoef] using BitListing.listWithWork_work_le (writeCheckWithWork index site) rows
    (2 * (C + 8) + 8) (fun row _ => hRow row)

section

variable {A : Type} {d r e f k t : ℕ}

/-- Write both check streams and both gate streams with counted field and framing passes. -/
def encodeOutputWithWork (order : Fin d ≃ A)
    (out : CompilationOutput A (ExtensionAddress k t) r e f) : Counted CompilationBitStreams :=
  let face := writeFaceWithWork order order
  let x := writeChecksWithWork (writeFaceWithWork (Equiv.refl (Fin r)) (Equiv.refl (Fin f))) face out.xChecks
  let z := writeChecksWithWork (writeFaceWithWork (Equiv.refl (Fin e)) (Equiv.refl (Fin r))) face out.zChecks
  let hadamards := BitListing.listWithWork face out.gates.1
  let gates := BitListing.listWithWork (BitListing.listWithWork (writeCNOTWithWork order order)) out.gates.2
  ⟨⟨x.value, z.value, hadamards.value, gates.value⟩, x.work + z.work + hadamards.work + gates.work⟩

theorem encodeOutputWithWork_work_le (order : Fin d ≃ A)
    (out : CompilationOutput A (ExtensionAddress k t) r e f) (W : ℕ)
    (hx : queryFaceWidth r f k t ≤ W) (hz : queryFaceWidth e r k t ≤ W)
    (hh : queryFaceWidth d d k t ≤ W) :
    (encodeOutputWithWork order out).work ≤ (2 * faceBitWork W + 32) * (encodeOutputWithWork order out).value.bitCount := by
  let C := faceBitWork W
  let face := writeFaceWithWork (k := k) (t := t) order order
  let xFace := writeFaceWithWork (k := k) (t := t) (Equiv.refl (Fin r)) (Equiv.refl (Fin f))
  let zFace := writeFaceWithWork (k := k) (t := t) (Equiv.refl (Fin e)) (Equiv.refl (Fin r))
  let gate := writeCNOTWithWork (k := k) (t := t) order order
  let x := writeChecksWithWork xFace face out.xChecks
  let z := writeChecksWithWork zFace face out.zChecks
  let h := BitListing.listWithWork face out.gates.1
  let g := BitListing.listWithWork (BitListing.listWithWork gate) out.gates.2
  have hFace p : (face p).work ≤ C * ((face p).value.length + 1) :=
    writeFaceWithWork_work_le _ _ p hh
  have hX : x.work ≤ (2 * C + 32) * x.value.length :=
    writeChecksWithWork_work_le xFace face out.xChecks C (fun p => writeFaceWithWork_work_le _ _ p hx) hFace
  have hZ : z.work ≤ (2 * C + 32) * z.value.length :=
    writeChecksWithWork_work_le zFace face out.zChecks C (fun p => writeFaceWithWork_work_le _ _ p hz) hFace
  have hH : h.work ≤ (2 * C + 32) * h.value.length :=
    (BitListing.listWithWork_work_le face out.gates.1 C (fun p _ => hFace p)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hGateLayer (layer) : (BitListing.listWithWork gate layer).work ≤
      ((2 * C + 8) + 8) * ((BitListing.listWithWork gate layer).value.length + 1) :=
    (BitListing.listWithWork_work_le gate layer (2 * C + 8)
      (fun p _ => writeCNOTWithWork_work_le _ _ p hh)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hG : g.work ≤ (2 * C + 32) * g.value.length :=
    (BitListing.listWithWork_work_le (BitListing.listWithWork gate) out.gates.2 ((2 * C + 8) + 8)
      (fun p _ => hGateLayer p)).trans (Nat.mul_le_mul_right _ (by omega))
  change x.work + z.work + h.work + g.work ≤
    (2 * C + 32) * (x.value.length + z.value.length + h.value.length + g.value.length)
  simp only [Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX hZ) hH) hG

end

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

theorem encodeOutputWithWork_value {k t : ℕ}
    (out : CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) :
    (encodeOutputWithWork fixed.labelOrder out).value = encodeOutput fixed out := by
  simp only [encodeOutputWithWork, encodeOutput, writeChecksWithWork_value, BitListing.listWithWork_value,
    writeFaceWithWork_value, writeCNOTWithWork_value]
  rfl

theorem compileAddressWidth_log_le (t : ℕ) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let n := Fintype.card (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) G)
    (familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t ≤ (fixed.seedCount + 1) * Nat.log 2 n := by
  let h := 2 ^ (8 * t)
  have hh := seed_order_le_log_block fixed t
  have hk : (familyBasisTable fixed.seedOrder t fixed.seedMatrix).size ≤ fixed.seedCount * h := kernelColumns_size_le _
  dsimp only
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left _ hh)) (Nat.lt_two_pow_self.le.trans hh)

set_option maxHeartbeats 1000000 in
/-- The complete serializer has at most fourth-power polylogarithmic overhead per physical face. -/
theorem encodeCompiledOutputWithWork_nearLinear :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let n := Fintype.card (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) G)
      (encodeOutputWithWork fixed.labelOrder (compile fixed t)).work ≤ C * n * (Nat.log 2 n) ^ 4 := by
  obtain ⟨B, hBits⟩ := compileBitStreams_bitCount_le fixed
  let d := 2 * fixed.pairCount
  let w₀ := 2 * Nat.clog 2 d + Nat.clog 2 r + Nat.clog 2 e + Nat.clog 2 f
  let W := w₀ + (fixed.seedCount + 1)
  let C := 2 * faceBitWork W + 32
  refine ⟨C * B, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let n := Fintype.card (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) G)
  let L := Nat.log 2 n
  let k := (familyBasisTable fixed.seedOrder t fixed.seedMatrix).size
  let w := w₀ + (k + 8 * t)
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hw : w ≤ W * L := calc
    _ ≤ w₀ * L + (fixed.seedCount + 1) * L :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hL) (compileAddressWidth_log_le fixed t)
    _ = _ := (Nat.add_mul ..).symm
  have hC : 2 * faceBitWork w + 32 ≤ C * L ^ 2 := calc
    _ ≤ 2 * (faceBitWork W * L ^ 2) + 32 * L ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (faceBitWork_scale hL hw))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
    _ = _ := by dsimp only [C]; ring
  have hx : queryFaceWidth r f k t ≤ w := by dsimp only [queryFaceWidth, w, w₀]; omega
  have hz : queryFaceWidth e r k t ≤ w := by dsimp only [queryFaceWidth, w, w₀]; omega
  have hh : queryFaceWidth d d k t ≤ w := by dsimp only [queryFaceWidth, w, w₀]; omega
  have hOutput : (encodeOutput fixed (compile fixed t)).bitCount ≤ B * n * L ^ 2 := by
    simpa only [compileBitStreams_eq] using hBits t
  change (encodeOutputWithWork fixed.labelOrder (compile fixed t)).work ≤ C * B * n * L ^ 4
  calc
    _ ≤ (2 * faceBitWork w + 32) * (encodeOutput fixed (compile fixed t)).bitCount :=
      (encodeOutputWithWork_work_le fixed.labelOrder (compile fixed t) w hx hz hh).trans_eq
        (congrArg (fun output : CompilationBitStreams => (2 * faceBitWork w + 32) * output.bitCount)
          (encodeOutputWithWork_value fixed (compile fixed t)))
    _ ≤ (C * L ^ 2) * (B * n * L ^ 2) := Nat.mul_le_mul hC hOutput
    _ = _ := by ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
