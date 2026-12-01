import QLDPCEncoding.BitListing
import QLDPCEncoding.CongruenceEnumerationWork

/-!
# Binary output for the congruence compiler

Each field uses its packed width. List markers preserve the boundaries
of check supports and gate layers. The output keeps the check families,
Hadamard sites and CNOT layers in four streams.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open QEC.Coding BitListing PackedArithmetic

private theorem ofFn_injective {n : ℕ} {U : Type} :
    Function.Injective (List.ofFn : (Fin n → U) → List U) := by
  intro x y he
  funext i
  have hx : i.val < (List.ofFn x).length := by simpa only [List.length_ofFn] using i.isLt
  have hy : i.val < (List.ofFn y).length := by simpa only [List.length_ofFn] using i.isLt
  have hr : (List.ofFn x)[i.val] = (List.ofFn y)[i.val] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hx, ← List.getElem?_eq_getElem hy, he]
  simpa only [List.getElem_ofFn] using hr

def writeFin {d : ℕ} (i : Fin d) : List Bool :=
  List.ofFn (fun j : Fin (Nat.clog 2 d) => i.val.testBit j.val)

private theorem prefixCode_writeFin (d : ℕ) : IsPrefixCode (writeFin (d := d)) := by
  apply prefixCode_of_fixed_width (Nat.clog 2 d) (fun _ => List.length_ofFn)
  intro x y he
  have hBits := ofFn_injective he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < Nat.clog 2 d
  · exact congrFun hBits ⟨i, hi⟩
  · have hd := (Nat.le_pow_clog (by decide : 1 < 2) d).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hd), Nat.testBit_lt_two_pow (y.isLt.trans_le hd)]

def writeAddress {k t : ℕ} (x : ExtensionAddress k t) : List Bool :=
  List.ofFn (fun i : Fin (k + 8 * t) => decide (addressBits x (finSumFinEquiv.symm i) = 1))

private theorem prefixCode_writeAddress (k t : ℕ) : IsPrefixCode (writeAddress (k := k) (t := t)) := by
  apply prefixCode_of_fixed_width (k + 8 * t) (fun _ => List.length_ofFn)
  intro x y he
  have hBits := ofFn_injective he
  have hOne : Function.Injective (fun b : Bit => decide (b = 1)) := by decide
  apply addressBits_injective
  funext j
  apply hOne
  simpa only [Equiv.symm_apply_apply] using congrFun hBits (finSumFinEquiv j)

def writeFace {U V : Type} {a b k t : ℕ} (left : Fin a ≃ U) (right : Fin b ≃ V) :
    Face U V (ExtensionAddress k t) → List Bool :=
  pair (writeFin ∘ left.symm) (pair (writeFin ∘ right.symm) writeAddress)

theorem prefixCode_writeFace {U V : Type} {a b k t : ℕ} (left : Fin a ≃ U)
    (right : Fin b ≃ V) : IsPrefixCode (writeFace (k := k) (t := t) left right) :=
  prefixCode_pair (IsPrefixCode.comp (prefixCode_writeFin a) left.symm.injective)
    (prefixCode_pair (IsPrefixCode.comp (prefixCode_writeFin b) right.symm.injective)
      (prefixCode_writeAddress k t))

theorem length_writeFace {U V : Type} {a b k t : ℕ} (left : Fin a ≃ U)
    (right : Fin b ≃ V) (p : Face U V (ExtensionAddress k t)) :
    (writeFace left right p).length = Nat.clog 2 a + (Nat.clog 2 b + (k + 8 * t)) := by
  simp only [writeFace, pair, List.length_append, Function.comp_apply, writeFin, writeAddress, List.length_ofFn]

private def writeChecks {I Q : Type} (index : I → List Bool) (site : Q → List Bool) :
    List ((Bool × I) × List Q) → List Bool :=
  list (pair (pair (fun b : Bool => [b]) index) (list site))

private theorem prefixCode_writeChecks {I Q : Type} {index : I → List Bool}
    {site : Q → List Bool} (hi : IsPrefixCode index) (hq : IsPrefixCode site) :
    IsPrefixCode (writeChecks index site) := by
  have hb : IsPrefixCode (fun b : Bool => [b]) :=
    prefixCode_of_fixed_width (write := fun b : Bool => [b]) 1 (fun _ => rfl)
      (by intro x y h; simpa using h)
  unfold writeChecks
  apply prefixCode_list
  apply prefixCode_pair
  · exact prefixCode_pair (left := fun b : Bool => [b]) (right := index) hb hi
  · exact prefixCode_list (write := site) hq

def writeCNOT {Q : Type} (site : Q → List Bool) (gate : CNOT Q) : List Bool :=
  pair site site (gate.control, gate.target)

theorem prefixCode_writeCNOT {Q : Type} {site : Q → List Bool} (h : IsPrefixCode site) :
    IsPrefixCode (writeCNOT site) := by
  exact IsPrefixCode.comp (f := fun g : CNOT Q => (g.control, g.target)) (prefixCode_pair h h) (by
    intro x y he
    cases x
    cases y
    simpa using he)

structure CompilationBitStreams where
  xChecks : List Bool
  zChecks : List Bool
  hadamards : List Bool
  cnots : List Bool

def CompilationBitStreams.bitCount (output : CompilationBitStreams) : ℕ :=
  output.xChecks.length + output.zChecks.length + output.hadamards.length + output.cnots.length

variable {k₀ k₁ m r e f : ℕ} (fixed : FixedFamilyData k₀ k₁ m r e f)

def encodeOutput {k t : ℕ}
    (output : CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f) :
    CompilationBitStreams :=
  let face := writeFace fixed.labelOrder fixed.labelOrder
  { xChecks := writeChecks (writeFace (Equiv.refl (Fin r)) (Equiv.refl (Fin f))) face output.xChecks
    zChecks := writeChecks (writeFace (Equiv.refl (Fin e)) (Equiv.refl (Fin r))) face output.zChecks
    hadamards := list face output.gates.1
    cnots := list (list (writeCNOT face)) output.gates.2 }

/-- The four streams determine the original rows, sites, gates and layer boundaries. -/
theorem encodeOutput_injective {k t : ℕ} :
    Function.Injective (encodeOutput fixed (k := k) (t := t)) := by
  have site : IsPrefixCode (writeFace (k := k) (t := t) fixed.labelOrder fixed.labelOrder) :=
    prefixCode_writeFace fixed.labelOrder fixed.labelOrder
  intro x y he
  have hx := IsPrefixCode.injective (prefixCode_writeChecks (prefixCode_writeFace
    (Equiv.refl (Fin r)) (Equiv.refl (Fin f))) site)
    (congrArg CompilationBitStreams.xChecks he)
  have hz := IsPrefixCode.injective (prefixCode_writeChecks (prefixCode_writeFace
    (Equiv.refl (Fin e)) (Equiv.refl (Fin r))) site)
    (congrArg CompilationBitStreams.zChecks he)
  have hh := IsPrefixCode.injective (prefixCode_list site) (congrArg CompilationBitStreams.hadamards he)
  have hc := IsPrefixCode.injective (prefixCode_list (prefixCode_list (prefixCode_writeCNOT site)))
    (congrArg CompilationBitStreams.cnots he)
  cases x
  cases y
  simp_all only [Prod.ext_iff, CompilationOutput.mk.injEq, true_and]

private theorem length_writeChecks_le {I Q : Type} (index : I → List Bool) (site : Q → List Bool)
    (rows : List ((Bool × I) × List Q)) (w s : ℕ)
    (hi : ∀ i, (index i).length + 1 ≤ w) (hq : ∀ p, (site p).length ≤ w)
    (hs : ∀ row ∈ rows, row.2.length ≤ s) :
    (writeChecks index site rows).length ≤ 1 + rows.length * (1 + (s + 1) * (1 + w)) := by
  apply length_list_le
  intro row hrow
  have hout := length_list_le site row.2 w (fun p _ => hq p)
  have hsites := hout.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hs row hrow)) _)
  simp only [pair, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  calc
    _ ≤ w + (1 + s * (1 + w)) := Nat.add_le_add (by simpa only [Nat.add_comm] using hi row.1.2) hsites
    _ = _ := by ring

private abbrev listingWidth (d r e f k t : ℕ) : ℕ :=
  1 + 2 * Nat.clog 2 d + Nat.clog 2 r + Nat.clog 2 e + Nat.clog 2 f + (k + 8 * t)

private abbrev recordWidth (d w : ℕ) : ℕ :=
  2 + (d * d + 1) * (1 + w) + 2 * w

private def recordCount {A X : Type}
    (out : CompilationOutput A X r e f) : ℕ :=
  out.xChecks.length + out.zChecks.length + out.gates.2.length +
    (out.gates.1.length + out.gates.2.flatten.length)

set_option maxHeartbeats 1000000 in
private theorem encodeOutput_bitCount_le {k t : ℕ}
    (out : CompilationOutput (NativeLabel k₀ k₁ m) (ExtensionAddress k t) r e f)
    (hx : ∀ row ∈ out.xChecks, row.2.length ≤ (2 * fixed.pairCount) * (2 * fixed.pairCount))
    (hz : ∀ row ∈ out.zChecks, row.2.length ≤ (2 * fixed.pairCount) * (2 * fixed.pairCount)) :
    let d := 2 * fixed.pairCount
    (encodeOutput fixed out).bitCount ≤ 4 + recordCount out * recordWidth d (listingWidth d r e f k t) := by
  let d := 2 * fixed.pairCount
  let w := listingWidth d r e f k t
  let b := recordWidth d w
  let face := writeFace (k := k) (t := t) fixed.labelOrder fixed.labelOrder
  let q := Nat.clog 2 d + (Nat.clog 2 d + (k + 8 * t))
  have hFace (p) : (face p).length = q := length_writeFace _ _ p
  have hq (p) : (face p).length ≤ w := by
    rw [hFace]
    dsimp only [q, w, listingWidth]
    omega
  have hi {a₁ a₂ : ℕ} (p : Face (Fin a₁) (Fin a₂) (ExtensionAddress k t))
      (h : Nat.clog 2 a₁ + Nat.clog 2 a₂ ≤ Nat.clog 2 r + Nat.clog 2 e + Nat.clog 2 f) :
      (writeFace (Equiv.refl _) (Equiv.refl _) p).length + 1 ≤ w := by
    rw [length_writeFace]
    dsimp only [w, listingWidth]
    omega
  have hr : 1 + (d * d + 1) * (1 + w) ≤ b := by dsimp only [b, recordWidth]; omega
  let bits := encodeOutput fixed out
  have hX : bits.xChecks.length ≤ 1 + out.xChecks.length * b :=
    (length_writeChecks_le _ face _ w (d * d) (fun p => hi p (by omega)) hq hx).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)
  have hZ : bits.zChecks.length ≤ 1 + out.zChecks.length * b :=
    (length_writeChecks_le _ face _ w (d * d) (fun p => hi p (by omega)) hq hz).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)
  have hb : 1 + 2 * w ≤ b := by dsimp only [b, recordWidth]; omega
  have hH : bits.hadamards.length ≤ 1 + out.gates.1.length * b :=
    (length_list_le face _ w (fun p _ => hq p)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hq' (gate : CNOT (Face (NativeLabel k₀ k₁ m) (NativeLabel k₀ k₁ m) (ExtensionAddress k t))) :
      (writeCNOT face gate).length = 2 * q := by
    simp only [writeCNOT, pair, List.length_append, hFace, two_mul]
  have hql : 1 + 2 * q ≤ b := by
    have hqw : q ≤ w := by dsimp only [q, w, listingWidth]; omega
    omega
  have hC : bits.cnots.length ≤ 1 + out.gates.2.length * b + out.gates.2.flatten.length * b := by
    change (list (list (writeCNOT face)) out.gates.2).length ≤ _
    rw [length_lists _ _ hq']
    have hl := Nat.mul_le_mul_left out.gates.2.length (show 2 ≤ b by dsimp only [b, recordWidth]; omega)
    rw [Nat.mul_comm out.gates.2.length 2] at hl
    exact Nat.add_le_add (Nat.add_le_add_left hl _) (Nat.mul_le_mul_left _ hql)
  change bits.bitCount ≤ 4 + recordCount out * b
  calc
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX hZ) hH) hC
    _ = _ := by unfold recordCount; ring

private theorem support_length_le {A B C D X : Type} {a b l : ℕ}
    (mul : X → X → X) (gl : A → X) (gr : B → X) (fl : A → A) (fr : B → B)
    (as : Fin a ≃ A) (bs : Fin b ≃ B) (order : Fin l ≃ Bool × Face C D X)
    (side : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B) :
    ∀ row ∈ OrderedNativeChecks.emitRows mul gl gr fl fr as bs order side u v,
      row.2.length ≤ a * b := by
  rintro ⟨i, s⟩ hs
  have hp := (OrderedNativeChecks.mem_emitRows mul gl gr fl fr as bs order side u v i s).mp hs
  subst s
  simpa only [OrderedNativeChecks.rowSupport, OrderedTranslationTerms.enumerate, List.length_map,
    List.length_finRange] using NativeCheckEmission.length_support_le mul gl gr fl fr
      (OrderedTranslationTerms.enumerate as) (OrderedTranslationTerms.enumerate bs)
      (side i.1).1 (side i.1).2 i.2.2.2 (u i.2.1) (v i.2.2.1)

theorem compile_check_support_length_le (t : ℕ) :
    let d := 2 * fixed.pairCount
    let out := compile fixed t
    (∀ row ∈ out.xChecks, row.2.length ≤ d * d) ∧ (∀ row ∈ out.zChecks, row.2.length ≤ d * d) := by
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let addresses := extensionOrdinal table.size t
  let rows := Equiv.refl (Fin r)
  let gen := familyGeneratorAddress fixed.seedOrder t table k₁ m
  let flip := fun a : NativeLabel k₀ k₁ m => (!a.1, a.2)
  constructor
  · exact support_length_le (multiplyExtension table) gen gen flip flip fixed.labelOrder fixed.labelOrder
      (OrderedNativeChecks.checkOrder rows (Equiv.refl (Fin f)) addresses) (fun h => (h, h))
      fixed.left.localData.check fixed.rightKernel
  · exact support_length_le (multiplyExtension table) gen gen flip flip fixed.labelOrder fixed.labelOrder
      (OrderedNativeChecks.checkOrder (Equiv.refl (Fin e)) rows addresses) (fun h => (!h, h))
      fixed.leftKernel fixed.right.localData.check

/-- Write the compiler's two check lists and its layered circuit in packed binary. -/
def compileBitStreams (t : ℕ) : CompilationBitStreams :=
  encodeOutput fixed (compileWithAddressWork fixed t).value

theorem compileBitStreams_eq (t : ℕ) :
    compileBitStreams fixed t = encodeOutput fixed (compile fixed t) := by
  rw [compileBitStreams, compileWithAddressWork_value]

set_option maxHeartbeats 1300000 in
/-- The complete output uses at most a constant times the number of qubits
times the square of its logarithm in bit writes. -/
theorem compileBitStreams_bitCount_le :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      (compileBitStreams fixed t).bitCount ≤ C * n * (Nat.log 2 n) ^ 2 := by
  let d := 2 * fixed.pairCount
  let a := fixed.seedCount
  let w₀ := listingWidth d r e f 0 0
  let b₀ := recordWidth d (w₀ + (a + 1))
  let c := 2 * r * f + 2 * e * r
  obtain ⟨D, S, hResources⟩ := hasLogarithmicCompilationResources fixed
  let R := c + D + S
  refine ⟨4 + R * b₀, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  let table := familyBasisTable fixed.seedOrder t fixed.seedMatrix
  let h := 2 ^ (8 * t)
  let g := 2 ^ (table.size + 8 * t)
  let w := listingWidth d r e f table.size t
  let out := compile fixed t
  have hn : 0 < n := Fintype.card_pos
  have hd : 0 < d := by
    rw [← Fintype.card_fin d, Fintype.card_congr fixed.labelOrder]
    exact Fintype.card_pos
  have hg : g ≤ n := by
    rw [show n = d * d * g from compile_block_card fixed t]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hd)
  have hs : h ≤ L := seed_order_le_log_block fixed t
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le hs
  have hWidth' : table.size + 8 * t ≤ (a + 1) * L := by
    have hk : table.size ≤ a * h := BinaryKernelElimination.kernelColumns_size_le _
    have ht : 8 * t ≤ h := Nat.lt_two_pow_self.le
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left _ hs)) (ht.trans hs)
  have hW : w ≤ (w₀ + (a + 1)) * L := by
    change w₀ + (table.size + 8 * t) ≤ _
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hL) hWidth'
  let w' := w₀ + (a + 1)
  have hB : recordWidth d w ≤ b₀ * L := calc
    _ ≤ 2 * L + (d * d + 1) * ((1 + w') * L) + 2 * (w' * L) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ hL)
        (Nat.mul_le_mul_left _ (by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add hL hW)))
        (Nat.mul_le_mul_left _ hW)
    _ = _ := by dsimp only [b₀, recordWidth, w']; ring
  obtain ⟨hx, hz, _, _, _⟩ := compile_bounds fixed t
  obtain ⟨hDepth, hGates⟩ := hResources t
  have hRows : out.xChecks.length + out.zChecks.length ≤ c * n * L := calc
    _ = c * g := by rw [hx, hz]; dsimp only [c]; ring
    _ ≤ c * n * L := (Nat.mul_le_mul_left _ hg).trans (Nat.le_mul_of_pos_right _ hL)
  have hLayers : out.gates.2.length ≤ D * n * L := calc
    _ ≤ D * L := (Nat.le_add_left ..).trans hDepth
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn)
  have hRecords : recordCount out ≤ R * n * L := calc
    _ ≤ c * n * L + D * n * L + S * n * L := Nat.add_le_add (Nat.add_le_add hRows hLayers) hGates
    _ = _ := by dsimp only [R]; ring
  obtain ⟨hX, hZ⟩ := compile_check_support_length_le fixed t
  change (compileBitStreams fixed t).bitCount ≤ (4 + R * b₀) * n * L ^ 2
  rw [compileBitStreams_eq]
  calc
    _ ≤ 4 + recordCount out * recordWidth d w := encodeOutput_bitCount_le fixed out hX hZ
    _ ≤ 4 * (n * L ^ 2) + (R * n * L) * (b₀ * L) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.mul_pos hn (Nat.pow_pos hL))) (Nat.mul_le_mul hRecords hB)
    _ = _ := by ring

/-- Bound the formula work after preparation together with the bits in the complete output. -/
theorem compile_address_work_and_output_bits_le :
    ∃ C : ℕ, ∀ t : ℕ,
      let G := familyGroup fixed.seedMatrix t
      let _ : Fintype G := familyGroupFintype fixed.seedMatrix t
      let A := NativeLabel k₀ k₁ m
      let n := Fintype.card (Face A A G)
      (compileWithAddressWork fixed t).work + (compileBitStreams fixed t).bitCount ≤
        C * n * (Nat.log 2 n) ^ 8 := by
  obtain ⟨C₁, h₁⟩ := compileWithAddressWork_nearLinear fixed
  obtain ⟨C₂, h₂⟩ := compileBitStreams_bitCount_le fixed
  refine ⟨C₁ + C₂, fun t => ?_⟩
  let G := familyGroup fixed.seedMatrix t
  let : Fintype G := familyGroupFintype fixed.seedMatrix t
  let A := NativeLabel k₀ k₁ m
  let n := Fintype.card (Face A A G)
  let L := Nat.log 2 n
  have hL : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le (seed_order_le_log_block fixed t)
  have hBits : (compileBitStreams fixed t).bitCount ≤ C₂ * n * L ^ 8 :=
    (h₂ t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide)))
  change (compileWithAddressWork fixed t).work + (compileBitStreams fixed t).bitCount ≤
    (C₁ + C₂) * n * L ^ 8
  calc
    _ ≤ C₁ * n * L ^ 8 + C₂ * n * L ^ 8 := Nat.add_le_add (h₁ t) hBits
    _ = _ := by ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
