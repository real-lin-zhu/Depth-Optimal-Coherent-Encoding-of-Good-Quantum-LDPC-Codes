import QLDPCEncoding.CongruenceIndexedPreparationWork
import QLDPCEncoding.CongruenceListingSerialization
import QLDPCEncoding.IndexedOrdinalWork

/-!
# Listing all entries from the prepared compiler

The same indexed compiler serves a single query or emits every entry.
The full listing scans each layer once and counts each entry read and
each test and update of its binary position.
The last step writes the lossless binary streams with the counted field
and framing passes used for replies.
-/

namespace QLDPCEncoding

namespace IndexedEntries

variable {A : Type}

theorem entry_work_eq_read (out : IndexedEntries A) (i : Fin out.size) :
    (out.entry i).work = (out.read i.val).work := by
  simp only [read, dif_pos i.isLt, Counted.map_work]

end IndexedEntries

namespace CongruenceSeed.SLThreeAddress

open BinaryWordWork

namespace CompilationEntries

variable {A X : Type} {r e f : ℕ}

/-- Number of stored index positions across the output records. -/
def entryCount (out : CompilationEntries A X r e f) : ℕ :=
  out.xChecks.size + out.zChecks.size + out.hadamards.size + (out.cnots.map IndexedEntries.size).sum

theorem entryCount_eq (out : CompilationEntries A X r e f) :
    let listing := out.materialize
    out.entryCount = listing.xChecks.length + listing.zChecks.length + listing.gates.1.length +
      listing.gates.2.flatten.length := by
  simp only [entryCount, materialize, List.length_flatten, List.map_map, Function.comp_def,
    IndexedEntries.values_length]

theorem sizes_le_entryCount (out : CompilationEntries A X r e f) :
    out.xChecks.size ≤ out.entryCount ∧ out.zChecks.size ≤ out.entryCount ∧ out.hadamards.size ≤ out.entryCount := by
  unfold entryCount
  exact ⟨by omega, by omega, by omega⟩

theorem layerSize_le_entryCount (out : CompilationEntries A X r e f)
    {l : IndexedEntries (CNOT (Face A A X))} (h : l ∈ out.cnots) : l.size ≤ out.entryCount := by
  have hm : l.values ∈ out.cnots.map IndexedEntries.values := List.mem_map.mpr ⟨l, h, rfl⟩
  calc
    _ = l.values.length := (IndexedEntries.values_length l).symm
    _ ≤ out.materialize.gates.2.flatten.length := (List.sublist_flatten_of_mem hm).length_le
    _ ≤ _ := (Nat.le_add_left _ _).trans_eq (entryCount_eq out).symm

def materializeWithWork (out : CompilationEntries A X r e f) : Counted (CompilationOutput A X r e f) := do
  let x ← out.xChecks.listWithWork
  let z ← out.zChecks.listWithWork
  let h ← out.hadamards.listWithWork
  let layers ← Counted.mapListWithWork out.cnots IndexedEntries.listWithWork
  pure ⟨x, z, h, layers⟩

theorem materializeWithWork_value (out : CompilationEntries A X r e f) :
    out.materializeWithWork.value = out.materialize := by
  simp only [materializeWithWork, Counted.bind_value, Counted.pure_value, IndexedEntries.listWithWork_value,
    Counted.mapListWithWork_value, materialize]

private theorem sum_layer_charges {A : Type} (layers : List (IndexedEntries A)) (K B : ℕ) :
    (layers.map (fun l => l.values.length * (K + B) + B)).sum =
      (layers.map IndexedEntries.values).flatten.length * (K + B) + B * layers.length := by
  induction layers with
  | nil => simp
  | cons layer layers ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, List.length_cons, ih]
    ring

theorem materializeWithWork_work_le (out : CompilationEntries A X r e f) (K : ℕ)
    (hx : ∀ i, (out.xChecks.entry i).work ≤ K) (hz : ∀ i, (out.zChecks.entry i).work ≤ K)
    (hh : ∀ i, (out.hadamards.entry i).work ≤ K)
    (hc : ∀ l ∈ out.cnots, ∀ i, (l.entry i).work ≤ K) :
    let B := ordinalReadWork 0 out.entryCount
    out.materializeWithWork.work ≤ out.entryCount * (K + B) + (3 * B + (B + 9) * out.cnots.length + 2) := by
  let B := ordinalReadWork 0 out.entryCount
  have bound {P : Type} (l : IndexedEntries P) (h : ∀ i, (l.entry i).work ≤ K) (hs : l.size ≤ out.entryCount) :
      l.listWithWork.work ≤ l.values.length * (K + B) + B := by
    have hb := ordinalReadWork_mono 0 hs
    exact (l.listWithWork_work_le K h).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)) hb)
  obtain ⟨hxs, hzs, hhs⟩ := out.sizes_le_entryCount
  have hl := Counted.mapListWithWork_work_le_sum out.cnots IndexedEntries.listWithWork
    (fun l => l.values.length * (K + B) + B)
    (fun l hl => bound l (hc l hl) (out.layerSize_le_entryCount hl))
  rw [sum_layer_charges] at hl
  have hLayers := hl.trans_eq (show _ =
      (out.cnots.map IndexedEntries.values).flatten.length * (K + B) + (B + 9) * out.cnots.length + 2 by ring)
  change out.materializeWithWork.work ≤ out.entryCount * (K + B) + (3 * B + (B + 9) * out.cnots.length + 2)
  rw [entryCount_eq]
  simp only [materializeWithWork, Counted.bind_work, Counted.pure_work, Nat.add_zero, materialize]
  calc
    _ ≤ (out.xChecks.values.length * (K + B) + B) + ((out.zChecks.values.length * (K + B) + B) +
        ((out.hadamards.values.length * (K + B) + B) +
          ((out.cnots.map IndexedEntries.values).flatten.length * (K + B) + (B + 9) * out.cnots.length + 2))) :=
      Nat.add_le_add (bound _ hx hxs) (Nat.add_le_add (bound _ hz hzs) (Nat.add_le_add (bound _ hh hhs) hLayers))
    _ = _ := by ring

theorem entry_work_le_readIncidence {I P : Type} (rows : IndexedEntries (I × List P))
    (i : Fin rows.size) (slot : ℕ) :
    (rows.entry i).work ≤ (readIncidence rows i.val slot).work := by
  simp only [readIncidence, Counted.bind_work, IndexedEntries.read, dif_pos i.isLt, Counted.map_work]
  exact Nat.le_add_right _ _

theorem entry_work_le_readCNOT (out : CompilationEntries A X r e f)
    (l : IndexedEntries (CNOT (Face A A X))) (j : ℕ) (h : out.cnots[j]? = some l) (i : Fin l.size) :
    (l.entry i).work ≤ (out.readCNOT j i.val).work := by
  simp only [readCNOT, IndexedEntries.readLayer, Counted.bind_work, IndexedEntries.readList_value,
    h, ← IndexedEntries.entry_work_eq_read]
  exact Nat.le_add_left _ _

end CompilationEntries

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

/-- Generate the complete binary listing using the same preparation as a query. -/
def compileIndexedBitStreamsWithWork (t : ℕ) : Counted CompilationBitStreams := do
  let prepared ← compileIndexedWithWork fixed t
  let listing ← prepared.output.materializeWithWork
  encodeOutputWithWork fixed.labelOrder listing

theorem compileIndexedBitStreamsWithWork_value (t : ℕ) :
    (compileIndexedBitStreamsWithWork fixed t).value = compileBitStreams fixed t := by
  simp only [compileIndexedBitStreamsWithWork, Counted.bind_value, CompilationEntries.materializeWithWork_value,
    encodeOutputWithWork_value, compileBitStreams_eq]
  have h := congrArg (fun x : CompilationWithSeed fixed t => encodeOutput fixed x.output)
    (compileIndexedWithWork_agrees fixed t)
  exact h

set_option maxHeartbeats 1000000 in
private theorem compiledCheckCount_le (t : ℕ) :
    let G := familyGroup fixed.seedMatrix t
    let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
    let n := Fintype.card (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) G)
    (compile fixed t).xChecks.length + (compile fixed t).zChecks.length ≤
      (2 * r * f + 2 * e * r) * n := by
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let d := 2 * fixed.pairCount
  let g := 2 ^ ((familyBasisTable fixed.seedOrder t fixed.seedMatrix).size + 8 * t)
  have hd : 0 < d := by
    rw [← Fintype.card_fin d, Fintype.card_congr fixed.labelOrder]
    exact Fintype.card_pos
  have hg : g ≤ n := by
    rw [show n = d * d * g from compile_block_card fixed t]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hd)
  have hx : (compile fixed t).xChecks.length = 2 * (r * (f * g)) := (compile_bounds fixed t).1
  have hz : (compile fixed t).zChecks.length = 2 * (e * (r * g)) := (compile_bounds fixed t).2.1
  change _ ≤ (2 * r * f + 2 * e * r) * n
  rw [hx, hz, Nat.add_mul]
  exact Nat.add_le_add ((by ac_rfl : 2 * (r * (f * g)) = (2 * r * f) * g).le.trans
      (Nat.mul_le_mul_left _ hg))
    ((by ac_rfl : 2 * (e * (r * g)) = (2 * e * r) * g).le.trans (Nat.mul_le_mul_left _ hg))

private theorem indexedListing_shape {t : ℕ} (ready : IndexedCompilationWithSeed fixed t)
    (reference : CompilationWithSeed fixed t) (C D S n L : ℕ)
    (hAgree : (⟨ready.seed, ready.output.materialize⟩ : CompilationWithSeed fixed t) = reference)
    (hL : 0 < L)
    (hChecks : reference.output.xChecks.length + reference.output.zChecks.length ≤ C * n)
    (hDepth : 1 + reference.output.gates.2.length ≤ D * L)
    (hGates : reference.output.gates.1.length + reference.output.gates.2.flatten.length ≤ S * n * L) :
    let out := ready.output
    let listing := out.materialize
    (listing.xChecks.length + listing.zChecks.length + listing.gates.1.length + listing.gates.2.flatten.length) ≤
      (C + S) * n * L ∧ out.cnots.length ≤ D * L := by
  let listing := ready.output.materialize
  have hCount : listing.xChecks.length + listing.zChecks.length +
      (listing.gates.1.length + listing.gates.2.flatten.length) =
      reference.output.xChecks.length + reference.output.zChecks.length +
        (reference.output.gates.1.length + reference.output.gates.2.flatten.length) :=
    congrArg (fun x : CompilationWithSeed fixed t => x.output.xChecks.length + x.output.zChecks.length +
      (x.output.gates.1.length + x.output.gates.2.flatten.length)) hAgree
  have hLen : ready.output.cnots.length = reference.output.gates.2.length := by
    simpa only [CompilationEntries.materialize, List.length_map] using
      congrArg (fun x : CompilationWithSeed fixed t => x.output.gates.2.length) hAgree
  have hsum : C * n * L + S * n * L = (C + S) * n * L :=
    (Nat.add_mul (C * n) (S * n) L).symm.trans (congrArg (fun x => x * L) (Nat.add_mul C S n).symm)
  refine ⟨?_, hLen.le.trans ((Nat.le_add_left _ 1).trans hDepth)⟩
  calc
    _ = listing.xChecks.length + listing.zChecks.length + (listing.gates.1.length + listing.gates.2.flatten.length) :=
      Nat.add_assoc _ _ _
    _ = _ := hCount
    _ ≤ C * n * L + S * n * L := Nat.add_le_add (hChecks.trans (Nat.le_mul_of_pos_right _ hL)) hGates
    _ = _ := hsum

set_option maxHeartbeats 600000 in
theorem compileIndexedWithWork_size_bounds :
    ∃ R D : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      let out := (compileIndexedWithWork fixed t).value.output
      out.entryCount ≤ R * n * Nat.log 2 n ∧ out.cnots.length ≤ D * Nat.log 2 n := by
  obtain ⟨D, S, hResources⟩ := hasLogarithmicCompilationResources fixed
  refine ⟨2 * r * f + 2 * e * r + S, D, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let ready := (compileIndexedWithWork fixed t).value
  let ref : CompilationWithSeed fixed t := ⟨familyBasisTable fixed.seedOrder t fixed.seedMatrix, compile fixed t⟩
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  obtain ⟨hCount, hDepth⟩ := indexedListing_shape fixed ready ref (2 * r * f + 2 * e * r) D S n L
    (compileIndexedWithWork_agrees fixed t) hL (compiledCheckCount_le fixed t) (hResources t).1 (hResources t).2
  exact ⟨(ready.output.entryCount_eq).le.trans hCount, hDepth⟩

set_option maxHeartbeats 1300000 in
private theorem compileIndexedMaterialize_nearLinear :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      ((compileIndexedWithWork fixed t).value.output.materializeWithWork).work ≤ C * n * (Nat.log 2 n) ^ 8 := by
  obtain ⟨Q, hQ⟩ := compileIndexedWithWork_query_polylog fixed
  obtain ⟨R, D, hSizes⟩ := compileIndexedWithWork_size_bounds fixed
  let B := 40 * (indexWorkConstant R + 1)
  refine ⟨R * (Q + B) + (3 * B + (B + 9) * D + 2), fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let out := (compileIndexedWithWork fixed t).value.output
  let K := Q * L ^ 7
  let C := ordinalReadWork 0 out.entryCount
  have hn : 0 < n := Fintype.card_pos
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  obtain ⟨hCount, hDepth⟩ := hSizes t
  have hRowX (i : Fin out.xChecks.size) : (out.xChecks.entry i).work ≤ K :=
    (CompilationEntries.entry_work_le_readIncidence _ i 0).trans (hQ t i.val 0 0 0 0).1
  have hRowZ (i : Fin out.zChecks.size) : (out.zChecks.entry i).work ≤ K :=
    (CompilationEntries.entry_work_le_readIncidence _ i 0).trans (hQ t i.val 0 0 0 0).2.1
  have hSite (i : Fin out.hadamards.size) : (out.hadamards.entry i).work ≤ K :=
    (IndexedEntries.entry_work_eq_read _ i).le.trans (hQ t 0 0 i.val 0 0).2.2.1
  have hGate (l : IndexedEntries _) (hl : l ∈ out.cnots) (i : Fin l.size) : (l.entry i).work ≤ K := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
    exact (CompilationEntries.entry_work_le_readCNOT out l j hj i).trans (hQ t 0 0 0 j i.val).2.2.2
  have hOrdinal : C ≤ B * L ^ 2 := by
    simpa only [C, B, Nat.mul_zero, Nat.add_zero] using ordinalReadWork_log_le 0 hL hCount
  have hC : C ≤ B * L ^ 7 := hOrdinal.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide)))
  have hEntryCap : K + C ≤ (Q + B) * L ^ 7 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hC _
  have hLayer : C + 9 ≤ (B + 9) * L ^ 7 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hC (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have hSmall (a j : ℕ) (hj : j ≤ 8) : a * L ^ j ≤ a * n * L ^ 8 :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hn) (Nat.pow_le_pow_right hL hj)
  have hInit : 2 ≤ 2 * n * L ^ 8 := by simpa only [pow_zero, Nat.mul_one] using hSmall 2 0 (by decide)
  change out.materializeWithWork.work ≤ (R * (Q + B) + (3 * B + (B + 9) * D + 2)) * n * L ^ 8
  calc
    _ ≤ (R * n * L) * ((Q + B) * L ^ 7) + (3 * (B * L ^ 7) + ((B + 9) * L ^ 7) * (D * L) + 2) :=
      (CompilationEntries.materializeWithWork_work_le out K hRowX hRowZ hSite hGate).trans
        (Nat.add_le_add (Nat.mul_le_mul hCount hEntryCap)
          (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hC) (Nat.mul_le_mul hLayer hDepth)) _))
    _ = R * (Q + B) * n * L ^ 8 + ((3 * B) * L ^ 7 + ((B + 9) * D) * L ^ 8 + 2) := by ring
    _ ≤ R * (Q + B) * n * L ^ 8 + ((3 * B) * n * L ^ 8 + ((B + 9) * D) * n * L ^ 8 + 2 * n * L ^ 8) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (hSmall _ 7 (by decide)) (hSmall _ 8 (by decide))) hInit) _
    _ = _ := by ring

private theorem compileIndexedBitStreamsWithWork_work (t : ℕ) :
    let prepared := compileIndexedWithWork fixed t
    (compileIndexedBitStreamsWithWork fixed t).work =
      prepared.work + (prepared.value.output.materializeWithWork.work +
        (encodeOutputWithWork fixed.labelOrder (compile fixed t)).work) := by
  simp only [compileIndexedBitStreamsWithWork, Counted.bind_work, CompilationEntries.materializeWithWork_value]
  let prepared := compileIndexedWithWork fixed t
  have h := congrArg (fun x : CompilationWithSeed fixed t => (encodeOutputWithWork fixed.labelOrder x.output).work)
    (compileIndexedWithWork_agrees fixed t)
  exact congrArg (fun work : ℕ => prepared.work + (prepared.value.output.materializeWithWork.work + work)) h

/-- Bound the counted preparation, entry scans and full serialization together. -/
theorem compileIndexedBitStreamsWithWork_nearLinear :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      (compileIndexedBitStreamsWithWork fixed t).work ≤ C * n * (Nat.log 2 n) ^ 8 := by
  obtain ⟨P, hP⟩ := compileIndexedWithWork_preparation_polylog fixed
  obtain ⟨M, hM⟩ := compileIndexedMaterialize_nearLinear fixed
  obtain ⟨B, hB⟩ := encodeCompiledOutputWithWork_nearLinear fixed
  refine ⟨P + M + B, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  have hn : 0 < n := Fintype.card_pos
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hPrep : (compileIndexedWithWork fixed t).work ≤ P * n * L ^ 8 :=
    (hP t).trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hn) (Nat.pow_le_pow_right hL (by decide : 7 ≤ 8)))
  have hOutput : (encodeOutputWithWork fixed.labelOrder (compile fixed t)).work ≤ B * n * L ^ 8 :=
    (hB t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide : 4 ≤ 8)))
  change (compileIndexedBitStreamsWithWork fixed t).work ≤ (P + M + B) * n * L ^ 8
  rw [compileIndexedBitStreamsWithWork_work]
  calc
    _ ≤ P * n * L ^ 8 + (M * n * L ^ 8 + B * n * L ^ 8) := Nat.add_le_add hPrep (Nat.add_le_add (hM t) hOutput)
    _ = _ := by ring

end CongruenceSeed.SLThreeAddress

end QLDPCEncoding
