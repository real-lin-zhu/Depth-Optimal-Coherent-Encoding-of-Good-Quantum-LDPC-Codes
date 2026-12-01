import QLDPCEncoding.CongruenceOutputBits
import QLDPCEncoding.BitListingWork
import QLDPCEncoding.OrdinalTableWork

/-!
# Counted binary records and replies

Local labels and group address fields use a binary cursor to write bits
in order. A query frames at most one record using the same markers as
the complete listing.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BitListing PackedArithmetic BinaryKernelElimination BinaryWordWork

/-- Per-bit budget for a field written with a binary cursor. -/
def outputBitWork (w : ℕ) : ℕ := 1630 * (w + 1) ^ 2

theorem outputBitWork_mono : Monotone outputBitWork := by
  intro a b h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)

private def writeWordWithWork {w : ℕ} (bit : Fin w → Bool) : Counted (List Bool) :=
  let entries : IndexedEntries Bool := ⟨w, fun i => ⟨bit i, 6 * (w + 1)⟩⟩
  entries.listWithWork

private theorem writeWordWithWork_value {w : ℕ} (bit : Fin w → Bool) :
    (writeWordWithWork bit).value = List.ofFn bit := by
  simp only [writeWordWithWork, IndexedEntries.listWithWork_value, IndexedEntries.values]

private theorem wordBudget_le (w : ℕ) :
    (6 * (w + 1) + ordinalReadWork 0 w) + (16 * (w + 1) ^ 2 + 4 * (w + 2)) ≤ outputBitWork w := by
  have hw : w + 1 ≤ (w + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hsetup : 4 * (w + 2) ≤ 8 * (w + 1) ^ 2 :=
    (by omega : 4 * (w + 2) ≤ 8 * (w + 1)).trans (Nat.mul_le_mul_left _ hw)
  calc
    _ ≤ (6 * (w + 1) ^ 2 + 1600 * (w + 1) ^ 2) + (16 * (w + 1) ^ 2 + 8 * (w + 1) ^ 2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (ordinalReadWork_size_le w))
        (Nat.add_le_add_left hsetup _)
    _ = _ := by unfold outputBitWork; ring

private theorem writeWordWithWork_add_work_le {w : ℕ} (bit : Fin w → Bool) (extra : ℕ)
    (h : extra ≤ 16 * (w + 1) ^ 2 + 4 * (w + 2)) :
    (writeWordWithWork bit).work + extra ≤ outputBitWork w * (w + 1) := by
  let entries : IndexedEntries Bool := ⟨w, fun i => ⟨bit i, 6 * (w + 1)⟩⟩
  let B := ordinalReadWork 0 w
  let K := 6 * (w + 1)
  have hw : (writeWordWithWork bit).work ≤ w * (K + B) + B := by
    have he := entries.listWithWork_work_le K (fun _ => Nat.le_refl _)
    rw [IndexedEntries.values_length] at he
    exact he
  have hs : (writeWordWithWork bit).work ≤ (K + B) * (w + 1) := calc
    _ ≤ w * (K + B) + B := hw
    _ ≤ w * (K + B) + (K + B) := Nat.add_le_add_left (Nat.le_add_left ..) _
    _ = _ := by rw [Nat.mul_succ, Nat.mul_comm w (K + B)]
  calc
    _ ≤ (K + B) * (w + 1) + (16 * (w + 1) ^ 2 + 4 * (w + 2)) * (w + 1) :=
      Nat.add_le_add hs (h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    _ = ((K + B) + (16 * (w + 1) ^ 2 + 4 * (w + 2))) * (w + 1) := (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (wordBudget_le w)

private theorem writeWordWithWork_work_le {w : ℕ} (bit : Fin w → Bool) :
    (writeWordWithWork bit).work ≤ outputBitWork w * (w + 1) := by
  simpa only [Nat.add_zero] using writeWordWithWork_add_work_le bit 0 (Nat.zero_le _)

private theorem finWidthWithWork_value (d : ℕ) :
    (ordinalWidthWithWork (d - 1)).value = Nat.clog 2 d := by
  rw [ordinalWidthWithWork_value]
  cases d with
  | zero => decide
  | succ d => rw [Nat.succ_sub_one]

private def writeFinWithWork {d : ℕ} (i : Fin d) : Counted (List Bool) :=
  let width := ordinalWidthWithWork (d - 1)
  let bits := writeWordWithWork (fun j : Fin width.value => i.val.testBit j.val)
  ⟨bits.value, bits.work + (width.work + 4 * (width.value + 2))⟩

private theorem writeFinWithWork_value {d : ℕ} (i : Fin d) :
    (writeFinWithWork i).value = writeFin i := by
  simp only [writeFinWithWork, writeWordWithWork_value, finWidthWithWork_value, writeFin, Fin.val_cast]

private theorem writeFinWithWork_work_le {d : ℕ} (i : Fin d) {W : ℕ} (h : Nat.clog 2 d ≤ W) :
    (writeFinWithWork i).work ≤ outputBitWork W * ((writeFinWithWork i).value.length + 1) := by
  let width := ordinalWidthWithWork (d - 1)
  have hw := writeWordWithWork_add_work_le (fun j : Fin width.value => i.val.testBit j.val)
    (width.work + 4 * (width.value + 2))
    (Nat.add_le_add_right (ordinalWidthWithWork_work_le (d - 1)) _)
  have hLen : (writeFinWithWork i).value.length = width.value := by
    rw [writeFinWithWork_value, writeFin, List.length_ofFn, finWidthWithWork_value]
  rw [hLen]
  exact hw.trans (Nat.mul_le_mul_right _ (outputBitWork_mono ((finWidthWithWork_value d).le.trans h)))

variable {A B : Type} {a b k t : ℕ}

private def writeSeedWithWork (x : Ordinal t) : Counted (List Bool) :=
  let bits := writeWordWithWork (fun j : Fin (8 * t) => x.val.testBit j.val)
  ⟨bits.value, bits.work + 4 * (8 * t + 1)⟩

private theorem writeSeedWithWork_value (x : Ordinal t) :
    (writeSeedWithWork x).value = List.ofFn (fun j : Fin (8 * t) => decide (ordinalBits x j = 1)) := by
  simp only [writeSeedWithWork, writeWordWithWork_value]
  apply congrArg List.ofFn
  funext j
  cases h : x.val.testBit j.val <;> simp [ordinalBits, h]

private def writeAddressWithWork (x : ExtensionAddress k t) : Counted (List Bool) :=
  concatWithWork (writeWordWithWork fun j : Fin k => decide (word x.1 j = 1)) (writeSeedWithWork x.2)

private theorem writeAddressWithWork_value (x : ExtensionAddress k t) :
    (writeAddressWithWork x).value = writeAddress x := by
  have hLeft (i : Fin k) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right k (8 * t)) i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  simp only [writeAddressWithWork, concatWithWork_value, writeWordWithWork_value, writeSeedWithWork_value,
    writeAddress, List.ofFn_add, hLeft, finSumFinEquiv_symm_apply_natAdd, addressBits, Sum.elim_inl, Sum.elim_inr]

private theorem writeAddressWithWork_work_le (x : ExtensionAddress k t) {W : ℕ} (h : k + 8 * t ≤ W) :
    (writeAddressWithWork x).work ≤ (2 * outputBitWork W + 8) * ((writeAddressWithWork x).value.length + 1) := by
  let dual := writeWordWithWork fun j : Fin k => decide (word x.1 j = 1)
  let seed := writeSeedWithWork x.2
  have hDual : dual.work ≤ outputBitWork W * (dual.value.length + 1) := by
    have hLen : dual.value.length = k := by simp only [dual, writeWordWithWork_value, List.length_ofFn]
    rw [hLen]
    exact (writeWordWithWork_work_le _).trans (Nat.mul_le_mul_right _
      (outputBitWork_mono ((Nat.le_add_right k (8 * t)).trans h)))
  have hSeed : seed.work ≤ outputBitWork W * (seed.value.length + 1) := by
    have hLen : seed.value.length = 8 * t := by simp only [seed, writeSeedWithWork_value, List.length_ofFn]
    rw [hLen]
    exact (writeWordWithWork_add_work_le (fun j : Fin (8 * t) => x.2.val.testBit j.val)
      (4 * (8 * t + 1)) (by omega)).trans (Nat.mul_le_mul_right _
        (outputBitWork_mono ((Nat.le_add_left (8 * t) k).trans h)))
  exact concatWithWork_work_le dual seed _ hDual hSeed

/-- Width of a face record with two local labels and one group address. -/
def queryFaceWidth (a b k t : ℕ) : ℕ :=
  Nat.clog 2 a + (Nat.clog 2 b + (k + 8 * t))

/-- Per-bit bound for a complete face record, including joins between fields. -/
def faceBitWork (w : ℕ) : ℕ := 2 * (2 * outputBitWork w + 8) + 8

theorem faceBitWork_scale {w W L : ℕ} (hL : 0 < L) (h : w ≤ W * L) :
    faceBitWork w ≤ faceBitWork W * L ^ 2 := by
  have hw : w + 1 ≤ (W + 1) * L := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add h hL
  have hb : outputBitWork w ≤ outputBitWork W * L ^ 2 := calc
    _ ≤ 1630 * ((W + 1) * L) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
    _ = _ := by unfold outputBitWork; ring
  calc
    _ = 4 * outputBitWork w + 24 := by unfold faceBitWork; ring
    _ ≤ 4 * (outputBitWork W * L ^ 2) + 24 * L ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
    _ = _ := by unfold faceBitWork; ring

def writeFaceWithWork (left : Fin a ≃ A) (right : Fin b ≃ B) (p : Face A B (ExtensionAddress k t)) :
    Counted (List Bool) :=
  concatWithWork (concatWithWork (writeFinWithWork (left.symm p.1)) (writeFinWithWork (right.symm p.2.1)))
    (writeAddressWithWork p.2.2)

theorem writeFaceWithWork_value (left : Fin a ≃ A) (right : Fin b ≃ B)
    (p : Face A B (ExtensionAddress k t)) :
    (writeFaceWithWork left right p).value = writeFace left right p := by
  simp only [writeFaceWithWork, concatWithWork_value, writeFinWithWork_value, writeAddressWithWork_value,
    writeFace, pair, Function.comp_apply, List.append_assoc]

theorem writeFaceWithWork_length (left : Fin a ≃ A) (right : Fin b ≃ B)
    (p : Face A B (ExtensionAddress k t)) :
    (writeFaceWithWork left right p).value.length = queryFaceWidth a b k t := by
  rw [writeFaceWithWork_value]
  exact length_writeFace left right p

theorem writeFaceWithWork_work_le (left : Fin a ≃ A) (right : Fin b ≃ B)
    (p : Face A B (ExtensionAddress k t)) {W : ℕ} (h : queryFaceWidth a b k t ≤ W) :
    (writeFaceWithWork left right p).work ≤ faceBitWork W * ((writeFaceWithWork left right p).value.length + 1) := by
  have hw : Nat.clog 2 a + (Nat.clog 2 b + (k + 8 * t)) ≤ W := h
  have ha := writeFinWithWork_work_le (left.symm p.1) (W := W) (by omega)
  have hb := writeFinWithWork_work_le (right.symm p.2.1) (W := W) (by omega)
  have haddr := writeAddressWithWork_work_le p.2.2 (W := W) (by omega)
  exact concatWithWork_work_le _ _ _ (concatWithWork_work_le _ _ _ ha hb) haddr

def writeCNOTWithWork (left : Fin a ≃ A) (right : Fin b ≃ B)
    (gate : CNOT (Face A B (ExtensionAddress k t))) : Counted (List Bool) :=
  concatWithWork (writeFaceWithWork left right gate.control) (writeFaceWithWork left right gate.target)

theorem writeCNOTWithWork_value (left : Fin a ≃ A) (right : Fin b ≃ B)
    (gate : CNOT (Face A B (ExtensionAddress k t))) :
    (writeCNOTWithWork left right gate).value = writeCNOT (writeFace left right) gate := by
  simp only [writeCNOTWithWork, concatWithWork_value, writeFaceWithWork_value, writeCNOT, pair]

theorem writeCNOTWithWork_length (left : Fin a ≃ A) (right : Fin b ≃ B)
    (gate : CNOT (Face A B (ExtensionAddress k t))) :
    (writeCNOTWithWork left right gate).value.length = 2 * queryFaceWidth a b k t := by
  simp only [writeCNOTWithWork, concatWithWork_value, List.length_append, writeFaceWithWork_length, two_mul]

theorem writeCNOTWithWork_work_le (left : Fin a ≃ A) (right : Fin b ≃ B)
    (gate : CNOT (Face A B (ExtensionAddress k t))) {W : ℕ} (h : queryFaceWidth a b k t ≤ W) :
    (writeCNOTWithWork left right gate).work ≤
      (2 * faceBitWork W + 8) * ((writeCNOTWithWork left right gate).value.length + 1) :=
  concatWithWork_work_le _ _ _ (writeFaceWithWork_work_le left right gate.control h)
    (writeFaceWithWork_work_le left right gate.target h)

def writeReply {P : Type} (write : P → List Bool) (reply : Option P) : List Bool :=
  list write reply.toList

theorem prefixCode_writeReply {P : Type} {write : P → List Bool} (h : IsPrefixCode write) :
    IsPrefixCode (writeReply write) := by
  intro x y tx ty he
  have he' : list write x.toList ++ tx = list write y.toList ++ ty := he
  obtain ⟨hx, ht⟩ := prefixCode_list (write := write) h
    (x := x.toList) (y := y.toList) (tailX := tx) (tailY := ty) he'
  refine ⟨?_, ht⟩
  cases x <;> cases y <;> simp_all

theorem prefixCode_writeFaceReply (left : Fin a ≃ A) (right : Fin b ≃ B) :
    IsPrefixCode (writeReply (writeFace (k := k) (t := t) left right)) :=
  prefixCode_writeReply (prefixCode_writeFace left right)

theorem prefixCode_writeCNOTReply (left : Fin a ≃ A) (right : Fin b ≃ B) :
    IsPrefixCode (writeReply (writeCNOT (writeFace (k := k) (t := t) left right))) :=
  prefixCode_writeReply (prefixCode_writeCNOT (prefixCode_writeFace left right))

def writeReplyWithWork {P : Type} (write : P → Counted (List Bool)) (reply : Option P) :
    Counted (List Bool) :=
  BitListing.listWithWork write reply.toList

theorem writeReplyWithWork_value {P : Type} (write : P → Counted (List Bool)) (reply : Option P) :
    (writeReplyWithWork write reply).value = writeReply (fun p => (write p).value) reply :=
  BitListing.listWithWork_value _ _

theorem writeReplyWithWork_work_le {P : Type} (write : P → Counted (List Bool)) (C : ℕ)
    (h : ∀ p, (write p).work ≤ C * ((write p).value.length + 1)) (reply : Option P) :
    (writeReplyWithWork write reply).work ≤ (C + 8) * (writeReplyWithWork write reply).value.length :=
  BitListing.listWithWork_work_le _ _ _ (fun p _ => h p)

private theorem writeReplyWithWork_length_le {P : Type} (write : P → Counted (List Bool)) (w : ℕ)
    (h : ∀ p, (write p).value.length ≤ w) (reply : Option P) :
    (writeReplyWithWork write reply).value.length ≤ w + 2 := by
  rw [writeReplyWithWork_value]
  cases reply with
  | none => simp [writeReply]
  | some p =>
    simp only [writeReply, Option.toList_some, list_cons, list_nil, List.length_cons, List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h p) _) _

/-- Budget for a one-record binary reply of face width `w`. -/
def queryReplyWork (w : ℕ) : ℕ := (2 * faceBitWork w + 16) * (2 * w + 2)

theorem writeFaceReply_work_le (left : Fin a ≃ A) (right : Fin b ≃ B)
    (reply : Option (Face A B (ExtensionAddress k t))) :
    (writeReplyWithWork (writeFaceWithWork left right) reply).work ≤ queryReplyWork (queryFaceWidth a b k t) := by
  let w := queryFaceWidth a b k t
  have hc := writeReplyWithWork_work_le (writeFaceWithWork left right) (faceBitWork w)
    (fun p => writeFaceWithWork_work_le left right p (Nat.le_refl w)) reply
  have hl := writeReplyWithWork_length_le (writeFaceWithWork left right) w
    (fun p => (writeFaceWithWork_length left right p).le) reply
  have hCoef : faceBitWork w + 8 ≤ 2 * faceBitWork w + 16 := by omega
  have hLen : w + 2 ≤ 2 * w + 2 := by omega
  exact hc.trans (Nat.mul_le_mul hCoef (hl.trans hLen))

theorem writeCNOTReply_work_le (left : Fin a ≃ A) (right : Fin b ≃ B)
    (reply : Option (CNOT (Face A B (ExtensionAddress k t)))) :
    (writeReplyWithWork (writeCNOTWithWork left right) reply).work ≤ queryReplyWork (queryFaceWidth a b k t) := by
  let w := queryFaceWidth a b k t
  have hc := writeReplyWithWork_work_le (writeCNOTWithWork left right) (2 * faceBitWork w + 8)
    (fun g => writeCNOTWithWork_work_le left right g (Nat.le_refl w)) reply
  have hl := writeReplyWithWork_length_le (writeCNOTWithWork left right) (2 * w)
    (fun g => (writeCNOTWithWork_length left right g).le) reply
  have hc' : (2 * faceBitWork w + 8) + 8 = 2 * faceBitWork w + 16 := by omega
  exact hc.trans (Nat.mul_le_mul hc'.le hl)

theorem queryReplyWork_scale {w W L : ℕ} (hL : 0 < L) (h : w ≤ W * L) :
    queryReplyWork w ≤ queryReplyWork W * L ^ 3 := by
  have hW : w + 1 ≤ (W + 1) * L := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add h hL
  have hB : 2 * faceBitWork w + 16 ≤ (2 * faceBitWork W + 16) * L ^ 2 := calc
    _ ≤ 2 * (faceBitWork W * L ^ 2) + 16 * L ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (faceBitWork_scale hL h))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
    _ = _ := by ring
  have hWidth : 2 * w + 2 ≤ (2 * W + 2) * L := calc
    _ = 2 * (w + 1) := by omega
    _ ≤ 2 * ((W + 1) * L) := Nat.mul_le_mul_left _ hW
    _ = _ := by ring
  calc
    _ ≤ ((2 * faceBitWork W + 16) * L ^ 2) * ((2 * W + 2) * L) := Nat.mul_le_mul hB hWidth
    _ = _ := by unfold queryReplyWork; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
