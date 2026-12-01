import QLDPCEncoding.CongruenceIndexedListingWork
import QLDPCEncoding.CongruenceQuerySerialization

/-!
# Binary replies from the indexed compiler

The request carries packed indices. The reader measures the range tests
and the packed decrements used in the layer and support scans. The response is a list containing
zero or one of the existing binary records. Its properties follow
from the exact indexed readers and the checked binary record writers.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination BinaryWordWork

inductive OutputQuery (I : Type) where
  | xIncidence (row slot : I)
  | zIncidence (row slot : I)
  | hadamard (site : I)
  | cnot (layer gate : I)

def OutputQuery.map {I J : Type} (f : I → J) : OutputQuery I → OutputQuery J
  | .xIncidence row slot => .xIncidence (f row) (f slot)
  | .zIncidence row slot => .zIncidence (f row) (f slot)
  | .hadamard site => .hadamard (f site)
  | .cnot layer gate => .cnot (f layer) (f gate)

namespace CompilationEntries

variable {A X : Type} {r e f w : ℕ}

def readPackedIncidence {I P : Type} (rows : IndexedEntries (I × List P)) (row slot : BitVec w) :
    Counted (Option P) := do
  let record ← rows.readPacked row
  match record with
  | none => pure none
  | some item => IndexedEntries.readListPacked item.2 slot

theorem readPackedIncidence_value {I P : Type} (rows : IndexedEntries (I × List P)) (row slot : BitVec w) :
    (readPackedIncidence rows row slot).value = (readIncidence rows row.toNat slot.toNat).value := by
  simp only [readPackedIncidence, readIncidence, Counted.bind_value, IndexedEntries.readPacked_value]
  cases (rows.read row.toNat).value <;> simp only [IndexedEntries.readListPacked_value, IndexedEntries.readList_value]

theorem readPackedIncidence_work_le {I P : Type} (rows : IndexedEntries (I × List P)) (row slot : BitVec w)
    (s : ℕ) (h : ∀ item ∈ rows.values, item.2.length ≤ s) :
    (readPackedIncidence rows row slot).work ≤ ordinalReadWork w rows.size +
      (readIncidence rows row.toNat slot.toNat).work + (24 * w + 4) * (s + 1) := by
  have hRead : (rows.read row.toNat).work ≤ (readIncidence rows row.toNat slot.toNat).work :=
    Nat.le_add_right _ _
  simp only [readPackedIncidence, Counted.bind_work, IndexedEntries.readPacked_value, IndexedEntries.read_value]
  apply Nat.add_le_add ((IndexedEntries.readPacked_work_le rows row).trans (Nat.add_le_add_left hRead _))
  split
  · exact Nat.zero_le _
  · rename_i record hr
    exact (IndexedEntries.readListPacked_work_le record.2 slot).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (h record (List.mem_of_getElem? hr)) _))

def readPackedCNOT (out : CompilationEntries A X r e f) (layer gate : BitVec w) :
    Counted (Option (CNOT (Face A A X))) := do
  let descriptor ← IndexedEntries.readListPacked out.cnots layer
  match descriptor with
  | none => pure none
  | some l => l.readPacked gate

theorem readPackedCNOT_value (out : CompilationEntries A X r e f) (layer gate : BitVec w) :
    (out.readPackedCNOT layer gate).value = (out.readCNOT layer.toNat gate.toNat).value := by
  simp only [readPackedCNOT, readCNOT, IndexedEntries.readLayer, Counted.bind_value,
    IndexedEntries.readListPacked_value, IndexedEntries.readList_value]
  cases out.cnots[layer.toNat]? <;> simp only [IndexedEntries.readPacked_value]

theorem readPackedCNOT_work_le (out : CompilationEntries A X r e f) (layer gate : BitVec w) :
    (out.readPackedCNOT layer gate).work ≤ (24 * w + 4) * (out.cnots.length + 1) +
      (ordinalReadWork w out.entryCount + (out.readCNOT layer.toNat gate.toNat).work) := by
  simp only [readPackedCNOT, Counted.bind_work, IndexedEntries.readListPacked_value]
  apply Nat.add_le_add (IndexedEntries.readListPacked_work_le out.cnots layer)
  split
  · exact Nat.zero_le _
  · rename_i l hl
    have hn : (l.read gate.toNat).work ≤ (out.readCNOT layer.toNat gate.toNat).work := by
      simp only [readCNOT, IndexedEntries.readLayer, Counted.bind_work, IndexedEntries.readList_value, hl]
      exact Nat.le_add_left _ _
    exact (IndexedEntries.readPacked_work_le l gate).trans
      (Nat.add_le_add (ordinalReadWork_mono w (out.layerSize_le_entryCount (List.mem_of_getElem? hl))) hn)

end CompilationEntries

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)
variable {k t w : ℕ}

/-- Select a record in the reference listing and encode its reply. -/
def encodeQuery
    (out : CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) :
    OutputQuery ℕ → List Bool
  | .xIncidence row slot => writeReply site ((out.xChecks[row]?).bind (fun entry => entry.2[slot]?))
  | .zIncidence row slot => writeReply site ((out.zChecks[row]?).bind (fun entry => entry.2[slot]?))
  | .hadamard index => writeReply site out.gates.1[index]?
  | .cnot layer gate => writeReply (writeCNOT site) ((out.gates.2[layer]?).bind (fun l => l[gate]?))
where
  site := writeFace fixed.labelOrder fixed.labelOrder

private def writeSiteReplyWithWork :
    Option (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) (ExtensionAddress k t)) → Counted (List Bool) :=
  writeReplyWithWork (writeFaceWithWork fixed.labelOrder fixed.labelOrder)

/-- Use the prepared readers to compute and serialize one reply. -/
def readQueryBitsWithWork
    (out : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) :
    OutputQuery ℕ → Counted (List Bool)
  | .xIncidence row slot => CompilationEntries.readIncidence out.xChecks row slot >>= writeSiteReplyWithWork fixed
  | .zIncidence row slot => CompilationEntries.readIncidence out.zChecks row slot >>= writeSiteReplyWithWork fixed
  | .hadamard index => out.hadamards.read index >>= writeSiteReplyWithWork fixed
  | .cnot layer gate => out.readCNOT layer gate >>=
      writeReplyWithWork (writeCNOTWithWork fixed.labelOrder fixed.labelOrder)

theorem readQueryBitsWithWork_value
    (out : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) (query : OutputQuery ℕ) :
    (readQueryBitsWithWork fixed out query).value = encodeQuery fixed out.materialize query := by
  cases query <;> simp only [readQueryBitsWithWork, encodeQuery, encodeQuery.site,
    writeSiteReplyWithWork, Counted.bind_value, writeReplyWithWork_value, writeFaceWithWork_value,
    writeCNOTWithWork_value, CompilationEntries.readIncidence_value, IndexedEntries.read_value,
    CompilationEntries.readCNOT_value, CompilationEntries.materialize]

theorem readQueryBitsWithWork_work_le
    (out : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) (K : ℕ)
    (hx : ∀ row slot, (CompilationEntries.readIncidence out.xChecks row slot).work ≤ K)
    (hz : ∀ row slot, (CompilationEntries.readIncidence out.zChecks row slot).work ≤ K)
    (hh : ∀ i, (out.hadamards.read i).work ≤ K) (hc : ∀ l i, (out.readCNOT l i).work ≤ K)
    (query : OutputQuery ℕ) :
    let d := 2 * fixed.pairCount
    (readQueryBitsWithWork fixed out query).work ≤ K + queryReplyWork (queryFaceWidth d d k t) := by
  let order := fixed.labelOrder
  cases query with
  | xIncidence row slot =>
    exact Nat.add_le_add (hx row slot) (writeFaceReply_work_le order order _)
  | zIncidence row slot =>
    exact Nat.add_le_add (hz row slot) (writeFaceReply_work_le order order _)
  | hadamard i =>
    exact Nat.add_le_add (hh i) (writeFaceReply_work_le order order _)
  | cnot layer i =>
    exact Nat.add_le_add (hc layer i) (writeCNOTReply_work_le order order _)

/-- Use the packed readers for the compiler's binary request interface. -/
def readPackedQueryBitsWithWork
    (out : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) :
    OutputQuery (BitVec w) → Counted (List Bool)
  | .xIncidence row slot => CompilationEntries.readPackedIncidence out.xChecks row slot >>= writeSiteReplyWithWork fixed
  | .zIncidence row slot => CompilationEntries.readPackedIncidence out.zChecks row slot >>= writeSiteReplyWithWork fixed
  | .hadamard index => out.hadamards.readPacked index >>= writeSiteReplyWithWork fixed
  | .cnot layer gate => out.readPackedCNOT layer gate >>=
      writeReplyWithWork (writeCNOTWithWork fixed.labelOrder fixed.labelOrder)

theorem readPackedQueryBitsWithWork_value
    (out : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) (query : OutputQuery (BitVec w)) :
    (readPackedQueryBitsWithWork fixed out query).value = (readQueryBitsWithWork fixed out (query.map BitVec.toNat)).value := by
  cases query <;> simp only [readPackedQueryBitsWithWork, readQueryBitsWithWork, OutputQuery.map,
    Counted.bind_value, CompilationEntries.readPackedIncidence_value, IndexedEntries.readPacked_value,
    CompilationEntries.readPackedCNOT_value]

theorem readPackedQueryBitsWithWork_work_le
    (out : CompilationEntries (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) (s : ℕ)
    (hx : ∀ row ∈ out.xChecks.values, row.2.length ≤ s)
    (hz : ∀ row ∈ out.zChecks.values, row.2.length ≤ s) (query : OutputQuery (BitVec w)) :
    (readPackedQueryBitsWithWork fixed out query).work ≤
      (readQueryBitsWithWork fixed out (query.map BitVec.toNat)).work +
        (ordinalReadWork w out.entryCount + (24 * w + 4) * (out.cnots.length + s + 1)) := by
  obtain ⟨hxs, hzs, hhs⟩ := out.sizes_le_entryCount
  have hs : (24 * w + 4) * (s + 1) ≤ (24 * w + 4) * (out.cnots.length + s + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left ..) _)
  have hl : (24 * w + 4) * (out.cnots.length + 1) ≤ (24 * w + 4) * (out.cnots.length + s + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right ..) _)
  cases query with
  | xIncidence row slot =>
    have h := CompilationEntries.readPackedIncidence_work_le out.xChecks row slot s hx
    have hsize := ordinalReadWork_mono w hxs
    simp only [readPackedQueryBitsWithWork, readQueryBitsWithWork, OutputQuery.map, Counted.bind_work,
      CompilationEntries.readPackedIncidence_value]
    omega
  | zIncidence row slot =>
    have h := CompilationEntries.readPackedIncidence_work_le out.zChecks row slot s hz
    have hsize := ordinalReadWork_mono w hzs
    simp only [readPackedQueryBitsWithWork, readQueryBitsWithWork, OutputQuery.map, Counted.bind_work,
      CompilationEntries.readPackedIncidence_value]
    omega
  | hadamard site =>
    have h := IndexedEntries.readPacked_work_le out.hadamards site
    have hsize := ordinalReadWork_mono w hhs
    simp only [readPackedQueryBitsWithWork, readQueryBitsWithWork, OutputQuery.map, Counted.bind_work,
      IndexedEntries.readPacked_value]
    omega
  | cnot layer gate =>
    have h := out.readPackedCNOT_work_le layer gate
    simp only [readPackedQueryBitsWithWork, readQueryBitsWithWork, OutputQuery.map, Counted.bind_work,
      CompilationEntries.readPackedCNOT_value]
    omega

/-- Prepare a level and return one binary reply to a packed request. -/
def compileQueryBitsWithWork (t : ℕ) {w : ℕ} (query : OutputQuery (BitVec w)) :
    Counted (List Bool) := do
  let ready ← compileIndexedWithWork fixed t
  readPackedQueryBitsWithWork fixed ready.output query

attribute [local irreducible] compileIndexedWithWork

theorem compileQueryBitsWithWork_value (t : ℕ) {w : ℕ} (query : OutputQuery (BitVec w)) :
    (compileQueryBitsWithWork fixed t query).value = encodeQuery fixed (compile fixed t) (query.map BitVec.toNat) := by
  simp only [compileQueryBitsWithWork, Counted.bind_value, readPackedQueryBitsWithWork_value, readQueryBitsWithWork_value]
  exact congrArg (fun result : CompilationWithSeed fixed t => encodeQuery fixed result.output (query.map BitVec.toNat))
    (compileIndexedWithWork_agrees fixed t)

private theorem queryFaceWidth_log_le (t : ℕ) :
    let d := 2 * fixed.pairCount
    let k := (compileIndexedWithWork fixed t).value.seed.size
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let A := NativeLabel k₀ k₁ m
    let n := Fintype.card (Face A A G)
    queryFaceWidth d d k t ≤ (2 * Nat.clog 2 d + (fixed.seedCount + 1)) * Nat.log 2 n := by
  let d := 2 * fixed.pairCount
  let k := (compileIndexedWithWork fixed t).value.seed.size
  let a := fixed.seedCount
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let b := Nat.clog 2 d
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hs : k = (familyBasisTable fixed.seedOrder t fixed.seedMatrix).size :=
    congrArg (fun x : CompilationWithSeed fixed t => x.seed.size) (compileIndexedWithWork_agrees fixed t)
  have hbits : k + 8 * t ≤ (a + 1) * L := by
    rw [hs]
    exact compileAddressWidth_log_le fixed t
  change b + (b + (k + 8 * t)) ≤ (2 * b + (a + 1)) * L
  calc
    _ = 2 * b + (k + 8 * t) := by rw [two_mul, Nat.add_assoc]
    _ ≤ (2 * b) * L + (a + 1) * L :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hL) hbits
    _ = _ := (Nat.add_mul ..).symm

private theorem packedQueryControls_log_le (n R D s w count layers : ℕ)
    (hL : 0 < Nat.log 2 n) (hCount : count ≤ R * n * Nat.log 2 n) (hLayers : layers ≤ D * Nat.log 2 n) :
    let L := Nat.log 2 n
    ordinalReadWork w count + (24 * w + 4) * (layers + s + 1) ≤
      40 * (indexWorkConstant R + 1) * L ^ 7 + (24 + 24 * (D + s + 1)) * ((w + 1) * L) := by
  let L := Nat.log 2 n
  let E := 40 * (indexWorkConstant R + 1)
  have hRange : ordinalReadWork w count ≤ E * L ^ 7 + 24 * w :=
    (ordinalReadWork_log_le w hL hCount).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide))) _)
  have hLen : layers + s + 1 ≤ (D + s + 1) * L := calc
    _ ≤ D * L + s * L + 1 * L :=
      Nat.add_le_add (Nat.add_le_add hLayers (Nat.le_mul_of_pos_right _ hL)) (Nat.le_mul_of_pos_right _ hL)
    _ = _ := by ring
  have hWidth : w ≤ (w + 1) * L := (Nat.le_succ w).trans (Nat.le_mul_of_pos_right _ hL)
  calc
    _ ≤ (E * L ^ 7 + 24 * ((w + 1) * L)) + (24 * (w + 1)) * ((D + s + 1) * L) :=
      Nat.add_le_add (hRange.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hWidth) _))
        (Nat.mul_le_mul (by omega) hLen)
    _ = _ := by ring

/-- One logarithmic width can represent every row, slot, site, layer and gate index. -/
theorem compileQueryBitsWithWork_width :
    ∃ W : ℕ, ∀ t,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let out := (compileIndexedWithWork fixed t).value.output
      let w := W * Nat.log 2 n
      out.entryCount < 2 ^ w ∧ out.cnots.length < 2 ^ w ∧ (2 * fixed.pairCount) ^ 2 < 2 ^ w := by
  obtain ⟨R, D, hSizes⟩ := compileIndexedWithWork_size_bounds fixed
  let S := (2 * fixed.pairCount) ^ 2
  let C := R + D + S
  refine ⟨indexWorkConstant C + 1, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  have hn : 0 < n := Fintype.card_pos
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  obtain ⟨hCount, hLayers⟩ := hSizes t
  have hCap (size d : ℕ) (hd : d ≤ C) (h : size ≤ d * n * L) :
      size < 2 ^ ((indexWorkConstant C + 1) * L) :=
    (Nat.le_pow_clog (by decide : 1 < 2) (size + 1)).trans
      (Nat.pow_le_pow_right (by decide) (ordinalWidth_log_le hL (h.trans
        (Nat.mul_le_mul_right L (Nat.mul_le_mul_right n hd)))))
  exact ⟨hCap _ R ((Nat.le_add_right R D).trans (Nat.le_add_right (R + D) S)) hCount,
    hCap _ D ((Nat.le_add_left D R).trans (Nat.le_add_right (R + D) S))
      (hLayers.trans (Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right _ hn))),
    hCap S S (Nat.le_add_left _ _) ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ hL))⟩

set_option maxHeartbeats 1500000 in
/-- Count preparation, range checks, scans and the reply for any request width. -/
theorem compileQueryBitsWithWork_work_le :
    ∃ C : ℕ, ∀ t w : ℕ, ∀ query : OutputQuery (BitVec w),
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let L := Nat.log 2 n
      (compileQueryBitsWithWork fixed t query).work ≤ C * (L ^ 7 + (w + 1) * L) := by
  obtain ⟨P, hP⟩ := compileIndexedWithWork_preparation_polylog fixed
  obtain ⟨Q, hQ⟩ := compileIndexedWithWork_query_polylog fixed
  obtain ⟨R, D, hSizes⟩ := compileIndexedWithWork_size_bounds fixed
  let d := 2 * fixed.pairCount
  let S := d * d
  let W := 2 * Nat.clog 2 d + (fixed.seedCount + 1)
  let E := 40 * (indexWorkConstant R + 1)
  let F := 24 + 24 * (D + S + 1)
  let M := P + (Q + queryReplyWork W) + E
  refine ⟨M + F, fun t w query => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let K := Q * L ^ 7
  let ready := compileIndexedWithWork fixed t
  let out := ready.value.output
  let replyWidth := queryFaceWidth d d ready.value.seed.size t
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hWidth : replyWidth ≤ W * L := queryFaceWidth_log_le fixed t
  have hWrite : queryReplyWork replyWidth ≤ queryReplyWork W * L ^ 7 :=
    (queryReplyWork_scale hL hWidth).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide)))
  have hQuery := readQueryBitsWithWork_work_le fixed out K
    (fun row slot => (hQ t row slot 0 0 0).1) (fun row slot => (hQ t row slot 0 0 0).2.1)
    (fun i => (hQ t 0 0 i 0 0).2.2.1) (fun l i => (hQ t 0 0 0 l i).2.2.2) (query.map BitVec.toNat)
  let checkSizes (listing : CompilationWithSeed fixed t) : Prop :=
    (∀ row ∈ listing.output.xChecks, row.2.length ≤ S) ∧ (∀ row ∈ listing.output.zChecks, row.2.length ≤ S)
  have hSupport : checkSizes ⟨ready.value.seed, out.materialize⟩ :=
    (congrArg checkSizes (compileIndexedWithWork_agrees fixed t)).mpr (compile_check_support_length_le fixed t)
  obtain ⟨hCount, hLayers⟩ := hSizes t
  have hPacked := readPackedQueryBitsWithWork_work_le fixed out S hSupport.1 hSupport.2 query
  have hControls := packedQueryControls_log_le n R D S w out.entryCount out.cnots.length hL hCount hLayers
  change ready.work + (readPackedQueryBitsWithWork fixed out query).work ≤ (M + F) * (L ^ 7 + (w + 1) * L)
  calc
    _ ≤ P * L ^ 7 + ((Q * L ^ 7 + queryReplyWork W * L ^ 7) + (E * L ^ 7 + F * ((w + 1) * L))) :=
      Nat.add_le_add (hP t) (hPacked.trans
        (Nat.add_le_add (hQuery.trans (Nat.add_le_add_left hWrite _)) hControls))
    _ = M * L ^ 7 + F * ((w + 1) * L) := by dsimp only [M]; ring
    _ ≤ (M + F) * L ^ 7 + (M + F) * ((w + 1) * L) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    _ = _ := by ring

/-- A logarithmic-width request retains the seventh-power polylogarithmic bound. -/
theorem compileQueryBitsWithWork_polylog (widthFactor : ℕ) :
    ∃ C : ℕ, ∀ t w : ℕ, ∀ query : OutputQuery (BitVec w),
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      w ≤ widthFactor * Nat.log 2 n →
        (compileQueryBitsWithWork fixed t query).work ≤ C * (Nat.log 2 n) ^ 7 := by
  obtain ⟨C, hC⟩ := compileQueryBitsWithWork_work_le fixed
  refine ⟨C * (widthFactor + 2), fun t w query hw => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hWidth : (w + 1) * L ≤ (widthFactor + 1) * L ^ 7 := calc
    _ ≤ (widthFactor * L + L) * L := Nat.mul_le_mul_right _ (Nat.add_le_add hw hL)
    _ = (widthFactor + 1) * L ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide))
  calc
    _ ≤ C * (L ^ 7 + (w + 1) * L) := hC t w query
    _ ≤ C * (L ^ 7 + (widthFactor + 1) * L ^ 7) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hWidth _)
    _ = _ := by ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
