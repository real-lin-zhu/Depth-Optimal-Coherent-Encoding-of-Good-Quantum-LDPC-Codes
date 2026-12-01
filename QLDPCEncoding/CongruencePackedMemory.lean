import QLDPCEncoding.BinaryCardinalityWork
import QLDPCEncoding.BinaryFormulaScan
import QLDPCEncoding.CongruenceInputMemory
import QLDPCEncoding.OrdinalTableWork

/-!
# Sequential bit memory for packed group arithmetic

The operand bits and the prepared tables occupy consecutive finite
blocks. Binary splits locate the ports while filling the memory.
Binary joins compute their addresses during formula evaluation, and
a packed decrement scans the requested bit.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic

open BinaryWordWork

variable {k t : ℕ}

private abbrev PortBlocks (k t : ℕ) :=
  (Bool × AddressBit k t) ⊕ ((Ordinal t × Ordinal t × Fin (8 * t)) ⊕
    ((Ordinal t × Fin (8 * t)) ⊕ (Bool × Ordinal t × Fin k × Fin k)))

private def portBlocks : Input k t ≃ PortBlocks k t where
  toFun
    | .dual b j => .inl (b, .inl j)
    | .seed b j => .inl (b, .inr j)
    | .product x y j => .inr (.inl (x, y, j))
    | .inverse x j => .inr (.inr (.inl (x, j)))
    | .action b x i j => .inr (.inr (.inr (b, x, i, j)))
  invFun
    | .inl (b, .inl j) => .dual b j
    | .inl (b, .inr j) => .seed b j
    | .inr (.inl (x, y, j)) => .product x y j
    | .inr (.inr (.inl (x, j))) => .inverse x j
    | .inr (.inr (.inr (b, x, i, j))) => .action b x i j
  left_inv := by intro p; cases p <;> rfl
  right_inv := by
    rintro (⟨b, i | j⟩ | ⟨x, y, j⟩ | ⟨x, j⟩ | ⟨b, x, i, j⟩) <;> rfl

def memorySize (k t : ℕ) : ℕ :=
  let w := 8 * t
  let h := 2 ^ w
  2 * (k + w) + (h * (h * w) + (h * w + 2 * (h * (k * k))))

private def portStepWork (n : ℕ) : ℕ := 64 * ((ordinalWidthWithWork n).value + 1) ^ 2

private theorem portStepWork_mono : Monotone portStepWork := by
  intro m n h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (ordinalWidthWithWork_mono h) 1) 2)

private theorem portStep_work_le {n w : ℕ} (h : w ≤ 60 * ((ordinalWidthWithWork n).value + 1) ^ 2) :
    w + 4 ≤ portStepWork n := by
  let z := (ordinalWidthWithWork n).value + 1
  calc
    _ ≤ 60 * z ^ 2 + 4 * z ^ 2 := Nat.add_le_add h
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    _ = _ := by change _ = 64 * z ^ 2; ring

/-- The reference order is a proof parameter. The stored layout supplies the computation. -/
private structure PortLayout (n : ℕ) (A : Type) (order : Fin n ≃ A) where
  size : ℕ
  size_eq : size = n
  decode : Fin n → Counted A
  encode : A → Counted (Fin n)
  decode_value : ∀ i, (decode i).value = order i
  encode_value : ∀ a, (encode a).value = order.symm a
  steps : ℕ
  decode_work : ∀ i, (decode i).work ≤ steps * portStepWork n
  encode_work : ∀ a, (encode a).work ≤ steps * portStepWork n

namespace PortLayout

variable {A B C D : Type} {m n : ℕ}

def productOrder (left : Fin m ≃ A) (right : Fin n ≃ B) : Fin (m * n) ≃ A × B :=
  finProdFinEquiv.symm.trans (left.prodCongr right)

def sumOrder (left : Fin m ≃ A) (right : Fin n ≃ B) : Fin (m + n) ≃ A ⊕ B :=
  finSumFinEquiv.symm.trans (left.sumCongr right)

variable {leftOrder : Fin m ≃ A} {rightOrder : Fin n ≃ B}

def slots (size : ℕ) (hsize : size = n) : PortLayout n (Fin n) (Equiv.refl _) where
  size := size
  size_eq := hsize
  decode := pure
  encode := pure
  decode_value _ := rfl
  encode_value _ := rfl
  steps := 0
  decode_work _ := Nat.zero_le _
  encode_work _ := Nat.zero_le _

def flag : PortLayout 2 Bool finTwoEquiv where
  size := 2
  size_eq := rfl
  decode i := ⟨finTwoEquiv i, 4⟩
  encode b := ⟨finTwoEquiv.symm b, 4⟩
  decode_value _ := rfl
  encode_value _ := rfl
  steps := 1
  decode_work _ := by
    simpa only [Nat.one_mul, Nat.zero_add] using (portStep_work_le (n := 2) (w := 0) (Nat.zero_le _))
  encode_work _ := by
    simpa only [Nat.one_mul, Nat.zero_add] using (portStep_work_le (n := 2) (w := 0) (Nat.zero_le _))

private theorem pairWork_le {size u v left right step p q : ℕ}
    (hs : step ≤ 60 * ((ordinalWidthWithWork size).value + 1) ^ 2)
    (hl : left ≤ p * portStepWork u) (hr : right ≤ q * portStepWork v)
    (hu : u ≤ size) (hv : v ≤ size) :
    step + (left + right) + 4 ≤ (1 + p + q) * portStepWork size := calc
  _ = step + 4 + (left + right) := by omega
  _ ≤ portStepWork size + (p * portStepWork size + q * portStepWork size) :=
    Nat.add_le_add (portStep_work_le hs) (Nat.add_le_add
      (hl.trans (Nat.mul_le_mul_left _ (portStepWork_mono hu)))
      (hr.trans (Nat.mul_le_mul_left _ (portStepWork_mono hv))))
  _ = _ := by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private def splitPair (stride : ℕ) (hstride : stride = n) (i : Fin (m * n)) :
    Counted (Fin m × Fin n) :=
  let split := splitMeasuredWithWork (m := m) (n := stride)
    (i.cast (congrArg (m * ·) hstride.symm))
  ⟨(split.value.1, split.value.2.cast hstride), split.work⟩

private theorem splitPair_eq (stride : ℕ) (hstride : stride = n) (i : Fin (m * n)) :
    splitPair stride hstride i = splitMeasuredWithWork i := by
  subst stride
  rfl

private def joinPair (stride size : ℕ) (hstride : stride = n) (hsize : size = m * n)
    (i : Fin m) (j : Fin n) : Counted (Fin (m * n)) :=
  Fin.cast (congrArg (m * ·) hstride) <$>
    joinMeasuredUsingSizeWithWork (n := stride) size (hsize.trans (congrArg (m * ·) hstride.symm))
      i (j.cast hstride.symm)

private theorem joinPair_eq (stride size : ℕ) (hstride : stride = n) (hsize : size = m * n)
    (i : Fin m) (j : Fin n) : joinPair stride size hstride hsize i j = joinMeasuredWithWork i j := by
  subst stride
  subst size
  rfl

def product (size : ℕ) (hsize : size = m * n)
    (left : PortLayout m A leftOrder) (right : PortLayout n B rightOrder) :
    PortLayout (m * n) (A × B) (productOrder leftOrder rightOrder) where
  size := size
  size_eq := hsize
  decode i :=
    let split := splitPair right.size right.size_eq i
    let a := left.decode split.value.1
    let b := right.decode split.value.2
    ⟨(a.value, b.value), split.work + (a.work + b.work) + 4⟩
  encode ab :=
    let a := left.encode ab.1
    let b := right.encode ab.2
    let joined := joinPair right.size size right.size_eq hsize a.value b.value
    ⟨joined.value, joined.work + (a.work + b.work) + 4⟩
  decode_value i := by
    simp only [splitPair_eq, splitMeasuredWithWork_value, left.decode_value, right.decode_value, productOrder,
      Equiv.trans_apply]
    rfl
  encode_value ab := by
    simp only [joinPair_eq, joinMeasuredWithWork_value, left.encode_value, right.encode_value]
    rfl
  steps := 1 + left.steps + right.steps
  decode_work i := by
    simp only [splitPair_eq]
    let ij := (splitMeasuredWithWork i).value
    exact pairWork_le (splitMeasuredWithWork_work_le_width i) (left.decode_work ij.1) (right.decode_work ij.2)
      (Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt ij.2.isLt))
      (Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt ij.1.isLt))
  encode_work ab := by
    simp only [joinPair_eq]
    let i := (left.encode ab.1).value
    let j := (right.encode ab.2).value
    exact pairWork_le (joinMeasuredWithWork_work_le_width i j) (left.encode_work ab.1) (right.encode_work ab.2)
      (Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt j.isLt))
      (Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt i.isLt))

def productWithWork (left : PortLayout m A leftOrder) (right : PortLayout n B rightOrder) :
    Counted (PortLayout (m * n) (A × B) (productOrder leftOrder rightOrder)) :=
  let size := multiplyNatWithWork left.size right.size
  let hsize := (multiplyNatWithWork_value ..).trans (congrArg₂ (· * ·) left.size_eq right.size_eq)
  ⟨product size.value hsize left right, size.work + 8⟩

theorem productWithWork_work_le {w : ℕ} (left : PortLayout m A leftOrder) (right : PortLayout n B rightOrder)
    (hm : m < 2 ^ w) (hn : n < 2 ^ w) :
    (productWithWork left right).work ≤ 120 * (w + 1) ^ 2 + 8 := by
  simp only [productWithWork, left.size_eq, right.size_eq]
  exact Nat.add_le_add_right (multiplyNatWithWork_work_le_of_fits hm hn) _

private def mapSide (left : A → Counted C) (right : B → Counted D) : A ⊕ B → Counted (C ⊕ D)
  | .inl a => Sum.inl <$> left a
  | .inr b => Sum.inr <$> right b

private theorem mapSide_value (left : A → Counted C) (right : B → Counted D) (ab : A ⊕ B) :
    (mapSide left right ab).value = ab.map (fun a => (left a).value) (fun b => (right b).value) := by
  cases ab <;> rfl

private theorem mapSide_work_le (left : A → Counted C) (right : B → Counted D) (ab : A ⊕ B) (K : ℕ)
    (hl : ∀ a, (left a).work ≤ K) (hr : ∀ b, (right b).work ≤ K) : (mapSide left right ab).work ≤ K := by
  cases ab with
  | inl a => exact hl a
  | inr b => exact hr b

private theorem sideWork_le {size sub step p q : ℕ}
    (hs : step ≤ 60 * ((ordinalWidthWithWork size).value + 1) ^ 2)
    (hsub : sub ≤ (p + q) * portStepWork size) :
    step + sub + 4 ≤ (1 + p + q) * portStepWork size := calc
  _ = step + 4 + sub := by omega
  _ ≤ portStepWork size + (p + q) * portStepWork size := Nat.add_le_add (portStep_work_le hs) hsub
  _ = _ := by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private def castLeft {u v : ℕ} (h : u = v) : Fin u ⊕ Fin n → Fin v ⊕ Fin n
  | .inl i => .inl (i.cast h)
  | .inr i => .inr i

private theorem castLeft_rfl : castLeft (n := n) (rfl : m = m) = id := by
  funext p
  cases p <;> rfl

private def splitBlocks (boundary size : ℕ) (hboundary : boundary = m) (hsize : size = m + n)
    (i : Fin (m + n)) : Counted (Fin m ⊕ Fin n) :=
  let eq := congrArg (· + n) hboundary
  castLeft hboundary <$>
    splitSumUsingSizeWithWork size (hsize.trans eq.symm) (i.cast eq.symm)

private theorem splitBlocks_eq (boundary size : ℕ) (hboundary : boundary = m) (hsize : size = m + n)
    (i : Fin (m + n)) : splitBlocks boundary size hboundary hsize i = splitSumWithWork i := by
  subst boundary
  subst size
  simp only [splitBlocks, castLeft_rfl]
  rfl

private def joinBlocks (boundary size : ℕ) (hboundary : boundary = m) (hsize : size = m + n)
    (p : Fin m ⊕ Fin n) : Counted (Fin (m + n)) :=
  let eq := congrArg (· + n) hboundary
  Fin.cast eq <$> joinSumUsingSizeWithWork size (hsize.trans eq.symm) (castLeft hboundary.symm p)

private theorem joinBlocks_eq (boundary size : ℕ) (hboundary : boundary = m) (hsize : size = m + n)
    (p : Fin m ⊕ Fin n) : joinBlocks boundary size hboundary hsize p = joinSumWithWork p := by
  subst boundary
  subst size
  simp only [joinBlocks, castLeft_rfl, id_eq]
  rfl

def sum (size : ℕ) (hsize : size = m + n)
    (left : PortLayout m A leftOrder) (right : PortLayout n B rightOrder) :
    PortLayout (m + n) (A ⊕ B) (sumOrder leftOrder rightOrder) where
  size := size
  size_eq := hsize
  decode i :=
    let split := splitBlocks left.size size left.size_eq hsize i
    let side := mapSide left.decode right.decode split.value
    ⟨side.value, split.work + side.work + 4⟩
  encode ab :=
    let side := mapSide left.encode right.encode ab
    let joined := joinBlocks left.size size left.size_eq hsize side.value
    ⟨joined.value, joined.work + side.work + 4⟩
  decode_value i := by
    simp only [splitBlocks_eq, mapSide_value, splitSumWithWork_value, left.decode_value, right.decode_value, sumOrder,
      Equiv.trans_apply]
    rfl
  encode_value ab := by
    simp only [joinBlocks_eq, joinSumWithWork_value, mapSide_value, left.encode_value, right.encode_value]
    rfl
  steps := 1 + left.steps + right.steps
  decode_work i := by
    simp only [splitBlocks_eq]
    refine sideWork_le (splitSumWithWork_work_le_width i) (mapSide_work_le _ _ _ _ ?_ ?_)
    · intro j
      exact (left.decode_work j).trans
        (Nat.mul_le_mul (Nat.le_add_right ..) (portStepWork_mono (Nat.le_add_right m n)))
    · intro j
      exact (right.decode_work j).trans
        (Nat.mul_le_mul (Nat.le_add_left ..) (portStepWork_mono (Nat.le_add_left n m)))
  encode_work ab := by
    simp only [joinBlocks_eq]
    refine sideWork_le (joinSumWithWork_work_le_width (mapSide left.encode right.encode ab).value)
      (mapSide_work_le _ _ _ _ ?_ ?_)
    · intro a
      exact (left.encode_work a).trans
        (Nat.mul_le_mul (Nat.le_add_right ..) (portStepWork_mono (Nat.le_add_right m n)))
    · intro b
      exact (right.encode_work b).trans
        (Nat.mul_le_mul (Nat.le_add_left ..) (portStepWork_mono (Nat.le_add_left n m)))

def sumWithWork (left : PortLayout m A leftOrder) (right : PortLayout n B rightOrder) :
    Counted (PortLayout (m + n) (A ⊕ B) (sumOrder leftOrder rightOrder)) :=
  let size := addNatWithWork left.size right.size
  let hsize := (addNatWithWork_value ..).trans (congrArg₂ (· + ·) left.size_eq right.size_eq)
  ⟨sum size.value hsize left right, size.work + 8⟩

theorem sumWithWork_work_le {w : ℕ} (left : PortLayout m A leftOrder) (right : PortLayout n B rightOrder)
    (hm : m < 2 ^ w) (hn : n < 2 ^ w) :
    (sumWithWork left right).work ≤ 60 * (w + 1) ^ 2 + 8 := by
  simp only [sumWithWork, left.size_eq, right.size_eq]
  exact Nat.add_le_add_right (addNatWithWork_work_le_of_fits hm hn) _

end PortLayout

private def blockOrder (k t : ℕ) : Fin (memorySize k t) ≃ PortBlocks k t :=
  let seed := Equiv.refl (Ordinal t)
  let digit := Equiv.refl (Fin (8 * t))
  let dual := Equiv.refl (Fin k)
  let flag := finTwoEquiv
  let operands := PortLayout.productOrder flag (PortLayout.sumOrder dual digit)
  let inverses := PortLayout.productOrder seed digit
  let products := PortLayout.productOrder seed inverses
  let actions := PortLayout.productOrder flag (PortLayout.productOrder seed (PortLayout.productOrder dual dual))
  PortLayout.sumOrder operands (PortLayout.sumOrder products (PortLayout.sumOrder inverses actions))

def inputOrder (k t : ℕ) : Fin (memorySize k t) ≃ Input k t :=
  let w := 8 * t
  let h := 2 ^ w
  let seed := Equiv.refl (Ordinal t)
  let operands : Fin (2 * (k + w)) ≃ Bool × AddressBit k t :=
    finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr finSumFinEquiv.symm)
  let products : Fin (h * (h * w)) ≃ Ordinal t × Ordinal t × Fin w :=
    finProdFinEquiv.symm.trans (seed.prodCongr finProdFinEquiv.symm)
  let inverses : Fin (h * w) ≃ Ordinal t × Fin w :=
    finProdFinEquiv.symm
  let actions : Fin (2 * (h * (k * k))) ≃ Bool × Ordinal t × Fin k × Fin k :=
    finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr
      (finProdFinEquiv.symm.trans (seed.prodCongr finProdFinEquiv.symm)))
  let tail := finSumFinEquiv.symm.trans (inverses.sumCongr actions)
  let tables := finSumFinEquiv.symm.trans (products.sumCongr tail)
  (finSumFinEquiv.symm.trans (operands.sumCongr tables)).trans portBlocks.symm

private theorem blockOrder_eq (k t : ℕ) :
    (blockOrder k t).trans portBlocks.symm = inputOrder k t := by
  have href (A B : Type) : (Equiv.refl A).prodCongr (Equiv.refl B) = Equiv.refl (A × B) :=
    Equiv.ext fun ⟨_, _⟩ => rfl
  simp only [blockOrder, PortLayout.productOrder, PortLayout.sumOrder, Equiv.sumCongr_refl, href, Equiv.trans_refl,
    inputOrder]
  rfl

private structure MemoryLayout (k t : ℕ) where
  ports : PortLayout (memorySize k t) (PortBlocks k t) (blockOrder k t)
  steps_eq : ports.steps = 13
  width : ℕ
  order : ℕ
  width_eq : width = 8 * t
  order_eq : order = 2 ^ (8 * t)

/-- Compute the block sizes and prepare the shared layout for one arithmetic evaluation. -/
private def prepareMemoryLayoutWithWork (k t : ℕ) : Counted (MemoryLayout k t) :=
  let width := multiplyNatWithWork 8 t
  let hw : width.value = 8 * t := multiplyNatWithWork_value 8 t
  let order := powerOfTwoWithWork width.value
  let ho : order.value = 2 ^ (8 * t) := (powerOfTwoWithWork_value _).trans (congrArg (2 ^ ·) hw)
  let seed := PortLayout.slots order.value ho
  let digit := PortLayout.slots width.value hw
  let dual := PortLayout.slots k rfl
  let flag := PortLayout.flag
  let operandFields := dual.sumWithWork digit
  let operands := flag.productWithWork operandFields.value
  let inverses := seed.productWithWork digit
  let products := seed.productWithWork inverses.value
  let square := dual.productWithWork dual
  let actionEntries := seed.productWithWork square.value
  let actions := flag.productWithWork actionEntries.value
  let tail := inverses.value.sumWithWork actions.value
  let tables := products.value.sumWithWork tail.value
  let ports := operands.value.sumWithWork tables.value
  ⟨⟨ports.value, rfl, width.value, order.value, hw, ho⟩,
    width.work + order.work + operandFields.work + operands.work + inverses.work + products.work +
      square.work + actionEntries.work + actions.work + tail.work + tables.work + ports.work + 16⟩

def memoryLayoutWork (k t : ℕ) : ℕ := (prepareMemoryLayoutWithWork k t).work

private def decodePort (layout : MemoryLayout k t) (i : Fin (memorySize k t)) : Counted (Input k t) :=
  let out := layout.ports.decode i
  ⟨portBlocks.symm out.value, out.work + 8⟩

private theorem decodePort_value (layout : MemoryLayout k t) (i : Fin (memorySize k t)) :
    (decodePort layout i).value = inputOrder k t i := by
  rw [← blockOrder_eq]
  simp only [decodePort, layout.ports.decode_value, Equiv.trans_apply]

private def encodePort (layout : MemoryLayout k t) (port : Input k t) : Counted (Fin (memorySize k t)) :=
  let out := layout.ports.encode (portBlocks port)
  ⟨out.value, out.work + 8⟩

private theorem encodePort_value (layout : MemoryLayout k t) (port : Input k t) :
    (encodePort layout port).value = (inputOrder k t).symm port := by
  rw [← blockOrder_eq]
  simp only [encodePort, layout.ports.encode_value]
  rfl

/-- Decode a memory position into its operand or table port, including layout preparation. -/
def inputPortWithWork (i : Fin (memorySize k t)) : Counted (Input k t) := do
  let layout ← prepareMemoryLayoutWithWork k t
  decodePort layout i

theorem inputPortWithWork_value (i : Fin (memorySize k t)) :
    (inputPortWithWork i).value = inputOrder k t i := by
  simp only [inputPortWithWork, Counted.bind_value, decodePort_value]

/-- Compute the position of a port, including layout preparation. -/
def inputPositionWithWork (port : Input k t) : Counted (Fin (memorySize k t)) := do
  let layout ← prepareMemoryLayoutWithWork k t
  encodePort layout port

theorem inputPositionWithWork_value (port : Input k t) :
    (inputPositionWithWork port).value = (inputOrder k t).symm port := by
  simp only [inputPositionWithWork, Counted.bind_value, encodePort_value]

private def inputPortWorkBound (k t : ℕ) : ℕ :=
  840 * ((ordinalWidthWithWork (memorySize k t)).value + 1) ^ 2

private theorem portLayoutBound (layout : MemoryLayout k t) :
    layout.ports.steps * portStepWork (memorySize k t) + 8 ≤ inputPortWorkBound k t := by
  let z := (ordinalWidthWithWork (memorySize k t)).value + 1
  rw [layout.steps_eq]
  calc
    _ ≤ 13 * (64 * z ^ 2) + 8 * z ^ 2 := Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))) _
    _ = _ := by change _ = 840 * z ^ 2; ring

private theorem decodePort_work_le (layout : MemoryLayout k t) (i : Fin (memorySize k t)) :
    (decodePort layout i).work ≤ inputPortWorkBound k t :=
  (Nat.add_le_add_right (layout.ports.decode_work i) 8).trans (portLayoutBound layout)

private theorem encodePort_work_le (layout : MemoryLayout k t) (port : Input k t) :
    (encodePort layout port).work ≤ inputPortWorkBound k t :=
  (Nat.add_le_add_right (layout.ports.encode_work (portBlocks port)) 8).trans (portLayoutBound layout)

theorem inputPortWithWork_work_le (i : Fin (memorySize k t)) :
    (inputPortWithWork i).work ≤ memoryLayoutWork k t + inputPortWorkBound k t :=
  Nat.add_le_add_left (decodePort_work_le _ i) _

theorem inputPositionWithWork_work_le (port : Input k t) :
    (inputPositionWithWork port).work ≤ memoryLayoutWork k t + inputPortWorkBound k t :=
  Nat.add_le_add_left (encodePort_work_le _ port) _

def bitMemory (tables : Tables k t) (x y : ExtensionAddress k t) : List Bit :=
  (List.finRange (memorySize k t)).map (inputs tables x y ∘ inputOrder k t)

theorem bitMemory_length (tables : Tables k t) (x y : ExtensionAddress k t) :
    (bitMemory tables x y).length = memorySize k t := by
  simp [bitMemory]

private def buildBitMemoryUsingLayoutWithWork (layout : MemoryLayout k t)
    (tables : Tables k t) (x y : ExtensionAddress k t) : Counted (List Bit) :=
  let reader := prepareInputReaderWithWork layout.width layout.order layout.width_eq layout.order_eq tables x y
  let bits := Counted.listOfFnUsingSizeWithWork layout.ports.size layout.ports.size_eq fun i => do
    let port ← decodePort layout i
    reader.value port
  ⟨bits.value, reader.work + bits.work⟩

/-- Fill the operand and table blocks with a measured cursor and port decoder. -/
def buildBitMemoryWithWork (tables : Tables k t) (x y : ExtensionAddress k t) : Counted (List Bit) := do
  let layout ← prepareMemoryLayoutWithWork k t
  buildBitMemoryUsingLayoutWithWork layout tables x y

private theorem buildBitMemoryUsingLayoutWithWork_value (layout : MemoryLayout k t)
    (tables : Tables k t) (x y : ExtensionAddress k t) :
    (buildBitMemoryUsingLayoutWithWork layout tables x y).value = bitMemory tables x y := by
  simp only [buildBitMemoryUsingLayoutWithWork, Counted.listOfFnUsingSizeWithWork_eq, Counted.listOfFnWithWork_value,
    Counted.bind_value, prepareInputReaderWithWork_value, decodePort_value, List.ofFn_eq_map, bitMemory, Function.comp_def]

theorem buildBitMemoryWithWork_value (tables : Tables k t) (x y : ExtensionAddress k t) :
    (buildBitMemoryWithWork tables x y).value = bitMemory tables x y := by
  simp only [buildBitMemoryWithWork, Counted.bind_value, buildBitMemoryUsingLayoutWithWork_value]

def bitMemoryWork (k t : ℕ) : ℕ :=
  inputReaderPreparationWork k t +
    (memorySize k t + 1) * (inputPortWorkBound k t + inputReaderPortWork k t + ordinalReadWork 0 (memorySize k t))

private theorem buildBitMemoryUsingLayoutWithWork_work_le (layout : MemoryLayout k t)
    (tables : Tables k t) (x y : ExtensionAddress k t) :
    (buildBitMemoryUsingLayoutWithWork layout tables x y).work ≤ bitMemoryWork k t := by
  simp only [buildBitMemoryUsingLayoutWithWork, Counted.listOfFnUsingSizeWithWork_eq, bitMemoryWork]
  exact Nat.add_le_add (prepareInputReaderWithWork_work_le ..)
    (Counted.listOfFnWithWork_work_le_read _ _ (fun i =>
      Nat.add_le_add (decodePort_work_le layout i) (prepareInputReaderWithWork_port_work_le ..)))

theorem buildBitMemoryWithWork_work_le (tables : Tables k t) (x y : ExtensionAddress k t) :
    (buildBitMemoryWithWork tables x y).work ≤ memoryLayoutWork k t + bitMemoryWork k t :=
  Nat.add_le_add_left (buildBitMemoryUsingLayoutWithWork_work_le _ tables x y) _

private theorem read_bitMemory (tables : Tables k t) (x y : ExtensionAddress k t) (p : Input k t) :
    (bitMemory tables x y).getD ((inputOrder k t).symm p).val 0 = inputs tables x y p := by
  have hp : ((inputOrder k t).symm p).val < (bitMemory tables x y).length := by
    rw [bitMemory_length]
    exact ((inputOrder k t).symm p).isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  simp [bitMemory, Function.comp_def]

private def readMemoryWithWork (layout : MemoryLayout k t) (memory : List Bit) (port : Input k t) : Counted Bit :=
  let position := encodePort layout port
  let result := IndexedEntries.readFiniteListUsingSizeWithWork layout.ports.size layout.ports.size_eq memory position.value
  ⟨result.value.getD 0, position.work + result.work + 4⟩

private theorem readMemoryWithWork_value (layout : MemoryLayout k t) (memory : List Bit) (port : Input k t) :
    (readMemoryWithWork layout memory port).value = memory.getD ((inputOrder k t).symm port).val 0 := by
  simp only [readMemoryWithWork, IndexedEntries.readFiniteListUsingSizeWithWork_eq, IndexedEntries.readFiniteListWithWork_value,
    encodePort_value, List.getD_eq_getElem?_getD]

private def memoryReadWork (k t : ℕ) : ℕ :=
  let w := (ordinalWidthWithWork (memorySize k t)).value + 1
  864 * w ^ 2 + 28 * w * (memorySize k t + 1) + 1

private theorem readMemoryWithWork_work_le (layout : MemoryLayout k t) (memory : List Bit)
    (hlen : memory.length = memorySize k t) (port : Input k t) :
    (readMemoryWithWork layout memory port).work ≤ memoryReadWork k t := by
  let w := (ordinalWidthWithWork (memorySize k t)).value
  let index := encodePort layout port
  have hp : index.work ≤ 840 * (w + 1) ^ 2 := encodePort_work_le layout port
  have hs := IndexedEntries.readFiniteListWithWork_work_le_width memory index.value
  rw [hlen] at hs
  simp only [readMemoryWithWork, IndexedEntries.readFiniteListUsingSizeWithWork_eq]
  calc
    _ ≤ 840 * (w + 1) ^ 2 + (16 * (w + 1) ^ 2 + 2 * w + (24 * w + 4) * (memorySize k t + 1)) + 4 :=
      Nat.add_le_add_right (Nat.add_le_add hp hs) _
    _ ≤ 864 * (w + 1) ^ 2 + 28 * (w + 1) * (memorySize k t + 1) + 1 := by nlinarith

def evalInMemory (memory : List Bit) (formula : BinaryFormula (Input k t)) : Bit × ℕ :=
  let layout := prepareMemoryLayoutWithWork k t
  let result := BinaryFormula.evalWithReads (readMemoryWithWork layout.value memory) formula
  (result.value, layout.work + result.work)

def evalFromMemory (tables : Tables k t) (x y : ExtensionAddress k t) (formula : BinaryFormula (Input k t)) :
    Bit × ℕ :=
  evalInMemory (bitMemory tables x y) formula

theorem evalFromMemory_eq (tables : Tables k t) (x y : ExtensionAddress k t) (formula : BinaryFormula (Input k t)) :
    (evalFromMemory tables x y formula).1 = BinaryFormula.eval (inputs tables x y) formula := by
  simp only [evalFromMemory, evalInMemory, BinaryFormula.evalWithReads_value, readMemoryWithWork_value, read_bitMemory]

theorem evalMemory_multiply {a : ℕ} (data : BinaryKernelElimination.State (a * 2 ^ (8 * t)))
    (x y : ExtensionAddress data.size t) (i : AddressBit data.size t) :
    (evalFromMemory (buildTables data) x y (multiplyFormula i)).1 = addressBits (multiplyExtension data x y) i :=
  (evalFromMemory_eq _ _ _ _).trans (eval_multiplyFormula data x y i)

theorem evalMemory_invert {a : ℕ} (data : BinaryKernelElimination.State (a * 2 ^ (8 * t)))
    (x : ExtensionAddress data.size t) (i : AddressBit data.size t) :
    (evalFromMemory (buildTables data) x x (invertFormula i)).1 = addressBits (invertExtension data x) i :=
  (evalFromMemory_eq _ _ _ _).trans (eval_invertFormula data x i)

private def evaluateOutputUsingLayoutWithWork (layout : MemoryLayout k t) (memory : List Bit)
    (operation : AddressBit k t → BinaryFormula (Input k t)) :
    Counted (ExtensionAddress k t) :=
  let evaluate := BinaryFormula.evalWithReads (readMemoryWithWork layout memory)
  addressFromBitsWithWork fun i => evaluate (operation i)

/-- Evaluate the formulas and assemble the output fields, including layout preparation. -/
def evaluateOutputWithWork (memory : List Bit) (operation : AddressBit k t → BinaryFormula (Input k t)) :
    Counted (ExtensionAddress k t) := do
  let layout ← prepareMemoryLayoutWithWork k t
  evaluateOutputUsingLayoutWithWork layout memory operation

theorem addressBits_evaluateOutputWithWork (memory : List Bit)
    (operation : AddressBit k t → BinaryFormula (Input k t)) :
    addressBits (evaluateOutputWithWork memory operation).value = fun i => (evalInMemory memory (operation i)).1 := by
  simp only [evaluateOutputWithWork, Counted.bind_value, evaluateOutputUsingLayoutWithWork,
    addressBits_fromBitsWithWork, evalInMemory]

/-- Fill and read the packed memory using one counted preparation of its layout. -/
def evaluateMemoryOperationWithWork (tables : Tables k t) (operation : AddressBit k t → BinaryFormula (Input k t))
    (x y : ExtensionAddress k t) : Counted (ExtensionAddress k t) := do
  let layout ← prepareMemoryLayoutWithWork k t
  let memory ← buildBitMemoryUsingLayoutWithWork layout tables x y
  evaluateOutputUsingLayoutWithWork layout memory operation

theorem addressBits_evaluateMemoryOperationWithWork (tables : Tables k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) (x y : ExtensionAddress k t) :
    addressBits (evaluateMemoryOperationWithWork tables operation x y).value =
      fun i => (evalFromMemory tables x y (operation i)).1 := by
  simp only [evaluateMemoryOperationWithWork, Counted.bind_value, buildBitMemoryUsingLayoutWithWork_value,
    evaluateOutputUsingLayoutWithWork, addressBits_fromBitsWithWork, evalFromMemory, evalInMemory]

def memoryOutputWork (tables : Tables k t) (x y : ExtensionAddress k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) : ℕ :=
  let layout := (prepareMemoryLayoutWithWork k t).value
  (evaluateOutputUsingLayoutWithWork layout (bitMemory tables x y) operation).work

def memoryOperationWork (tables : Tables k t) (x y : ExtensionAddress k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) : ℕ :=
  (evaluateMemoryOperationWithWork tables operation x y).work

theorem memoryOutputWork_le (tables : Tables k t) (x y : ExtensionAddress k t)
    (operation : AddressBit k t → BinaryFormula (Input k t)) :
    memoryOutputWork tables x y operation ≤ outputWork operation * memoryReadWork k t + addressPackingWork k t := by
  let layout := (prepareMemoryLayoutWithWork k t).value
  let evaluate := BinaryFormula.evalWithReads (readMemoryWithWork layout (bitMemory tables x y))
  have hc : 1 ≤ memoryReadWork k t := Nat.le_add_left ..
  have he : (∑ i, (evaluate (operation i)).work) ≤ outputWork operation * memoryReadWork k t := by
    unfold outputWork
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hh := BinaryFormula.evalWithReads_work_le (readMemoryWithWork layout (bitMemory tables x y)) _ hc
      (readMemoryWithWork_work_le layout _ (bitMemory_length tables x y)) (operation i)
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  calc
    _ ≤ (∑ i, (evaluate (operation i)).work) + addressPackingWork k t :=
      addressFromBitsWithWork_work_le_sum _
    _ ≤ _ := Nat.add_le_add_right he _

theorem memorySize_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    memorySize k t ≤ (2 * a * a + 2 * a + 4) * (2 ^ (8 * t)) ^ 3 := by
  let w := 8 * t
  let h := 2 ^ w
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hw : w ≤ h := (Nat.lt_two_pow_self).le
  have hs : h * h ≤ h * h * h := Nat.le_mul_of_pos_right _ hp
  have hh : h ≤ h * h * h := (Nat.le_mul_of_pos_right _ hp).trans hs
  change 2 * (k + w) + (h * (h * w) + (h * w + 2 * (h * (k * k)))) ≤ _
  calc
    _ ≤ 2 * (a * (h * h * h) + (h * h * h)) +
        (h * (h * h) + (h * h * h + 2 * (h * ((a * h) * (a * h))))) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add
        (hsize.trans (Nat.mul_le_mul_left a hh)) (hw.trans hh)))
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
          (Nat.add_le_add ((Nat.mul_le_mul_left _ hw).trans hs)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hsize hsize)))))
    _ = _ := by ring

private abbrev memorySizeFactor (a : ℕ) := 2 * a * a + 2 * a + 4
private abbrev memoryWidthFactor (a : ℕ) := memorySizeFactor a + 4

private abbrev layoutWidthOffset (a : ℕ) := memorySizeFactor a + a + 20
private abbrev layoutArithmeticFactor (a : ℕ) := 120 * (layoutWidthOffset a + 4) ^ 2 + 8

def memoryLayoutConstant (a : ℕ) : ℕ := 11 * layoutArithmeticFactor a + 2056

set_option maxHeartbeats 1000000 in
/-- Bound the shared layout and the calculation of its stored dimensions. -/
theorem memoryLayoutWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    memoryLayoutWork k t ≤ memoryLayoutConstant a * (2 ^ (8 * t)) ^ 3 := by
  let s := 8 * t
  let h := 2 ^ s
  let M := layoutWidthOffset a
  let w := M + s * 3
  let charge := 120 * (w + 1) ^ 2 + 8
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hh3 : h ≤ h ^ 3 := Nat.le_self_pow (by decide) _
  have hFactor : memorySizeFactor a ≤ M := (Nat.le_add_right ..).trans (Nat.le_add_right _ 20)
  have hOffset : 20 ≤ M := Nat.le_add_left ..
  have hFit {x : ℕ} (hx : x ≤ M * h ^ 3) : x < 2 ^ w := calc
    _ ≤ M * h ^ 3 := hx
    _ < 2 ^ M * h ^ 3 := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos hp)
    _ = _ := by dsimp only [w]; rw [pow_add (2 : ℕ) M (s * 3), pow_mul (2 : ℕ) s 3]
  have hSmall {x : ℕ} (hx : x ≤ M) : x < 2 ^ w :=
    hFit (hx.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)))
  have hBlock {x : ℕ} (hx : x ≤ memorySize k t) : x < 2 ^ w :=
    hFit (hx.trans ((memorySize_polynomial hsize).trans (Nat.mul_le_mul_right _ hFactor)))
  have hSeed : h < 2 ^ w := hFit (hh3.trans (Nat.le_mul_of_pos_left _ ((by decide : 0 < 20).trans_le hOffset)))
  have hDigit : s < 2 ^ w := Nat.lt_two_pow_self.le.trans_lt hSeed
  have hLevel : t < 2 ^ w := (by dsimp only [s]; omega : t ≤ s).trans_lt hDigit
  have hTwo : 2 < 2 ^ w := hSmall ((by decide : 2 ≤ 20).trans hOffset)
  have hEight : 8 < 2 ^ w := hSmall ((by decide : 8 ≤ 20).trans hOffset)
  have hOperands : 2 * (k + s) ≤ memorySize k t := Nat.le_add_right ..
  have hFields : k + s ≤ memorySize k t :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hOperands
  have hDual : k < 2 ^ w := hBlock ((Nat.le_add_right k s).trans hFields)
  have hTables : h * (h * s) + (h * s + 2 * (h * (k * k))) ≤ memorySize k t := Nat.le_add_left ..
  have hTail : h * s + 2 * (h * (k * k)) ≤ memorySize k t := (Nat.le_add_left ..).trans hTables
  have hInverse : h * s ≤ memorySize k t := (Nat.le_add_right ..).trans hTail
  have hProduct : h * (h * s) ≤ memorySize k t := (Nat.le_add_right ..).trans hTables
  have hActions : 2 * (h * (k * k)) ≤ memorySize k t := (Nat.le_add_left ..).trans hTail
  have hActionEntries : h * (k * k) ≤ memorySize k t :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hActions
  have hSquare : k * k ≤ memorySize k t := (Nat.le_mul_of_pos_left _ hp).trans hActionEntries
  let width := multiplyNatWithWork 8 t
  let hw : width.value = s := multiplyNatWithWork_value 8 t
  let order := powerOfTwoWithWork width.value
  let ho : order.value = h := (powerOfTwoWithWork_value _).trans (congrArg (2 ^ ·) hw)
  let seed := PortLayout.slots order.value ho
  let digit := PortLayout.slots width.value hw
  let dual := PortLayout.slots k rfl
  let flag := PortLayout.flag
  let fields := dual.sumWithWork digit
  let operands := flag.productWithWork fields.value
  let inverses := seed.productWithWork digit
  let products := seed.productWithWork inverses.value
  let square := dual.productWithWork dual
  let entries := seed.productWithWork square.value
  let actions := flag.productWithWork entries.value
  let tail := inverses.value.sumWithWork actions.value
  let tables := products.value.sumWithWork tail.value
  let ports := operands.value.sumWithWork tables.value
  have hWidthWork : width.work ≤ charge :=
    (multiplyNatWithWork_work_le_of_fits hEight hLevel).trans (Nat.le_add_right ..)
  have hOrderWork : order.work ≤ 2040 * h ^ 3 := calc
    _ ≤ 2040 * (width.value + 1) ^ 3 := powerOfTwoWithWork_work_le _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [hw]; exact Nat.lt_two_pow_self) 3)
  have hFieldsWork : fields.work ≤ charge := (PortLayout.sumWithWork_work_le dual digit hDual hDigit).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  have hOperandsWork : operands.work ≤ charge := PortLayout.productWithWork_work_le flag _ hTwo (hBlock hFields)
  have hInverseWork : inverses.work ≤ charge := PortLayout.productWithWork_work_le seed digit hSeed hDigit
  have hProductWork : products.work ≤ charge := PortLayout.productWithWork_work_le seed _ hSeed (hBlock hInverse)
  have hSquareWork : square.work ≤ charge := PortLayout.productWithWork_work_le dual dual hDual hDual
  have hEntriesWork : entries.work ≤ charge := PortLayout.productWithWork_work_le seed _ hSeed (hBlock hSquare)
  have hActionsWork : actions.work ≤ charge := PortLayout.productWithWork_work_le flag _ hTwo (hBlock hActionEntries)
  have hTailWork : tail.work ≤ charge :=
    (PortLayout.sumWithWork_work_le _ _ (hBlock hInverse) (hBlock hActions)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  have hTablesWork : tables.work ≤ charge :=
    (PortLayout.sumWithWork_work_le _ _ (hBlock hProduct) (hBlock hTail)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  have hPortsWork : ports.work ≤ charge :=
    (PortLayout.sumWithWork_work_le _ _ (hBlock hOperands) (hBlock hTables)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  have hWidth : w + 1 ≤ (M + 4) * (s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hMul := Nat.mul_le_mul_right s (by omega : 3 ≤ M + 4)
    dsimp only [w]
    omega
  have hCharge : charge ≤ layoutArithmeticFactor a * h ^ 3 := calc
    _ ≤ 120 * ((M + 4) * (s + 1)) ^ 2 + 8 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWidth 2)) _
    _ = 120 * (M + 4) ^ 2 * (s + 1) ^ 2 + 8 := by ring
    _ ≤ 120 * (M + 4) ^ 2 * h ^ 3 + 8 * h ^ 3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ((seedWidth_sq_le t).trans hh3))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by change _ = (120 * (M + 4) ^ 2 + 8) * h ^ 3; ring
  change width.work + order.work + fields.work + operands.work + inverses.work + products.work +
    square.work + entries.work + actions.work + tail.work + tables.work + ports.work + 16 ≤ _
  calc
    _ ≤ 11 * charge + (2040 * h ^ 3 + 16) := by omega
    _ ≤ 11 * (layoutArithmeticFactor a * h ^ 3) + (2040 * h ^ 3 + 16 * h ^ 3) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hCharge)
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)) _)
    _ = _ := by unfold memoryLayoutConstant; ring

private theorem memoryCount_le {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    memorySize k t + 1 ≤ (memorySizeFactor a + 1) * (2 ^ (8 * t)) ^ 3 := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (memorySize_polynomial hsize) (Nat.pow_pos (Nat.pow_pos (by decide)))

private theorem memoryWidth_le {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    (ordinalWidthWithWork (memorySize k t)).value + 1 ≤ memoryWidthFactor a * (8 * t + 1) := by
  let h := 2 ^ (8 * t)
  let s := 8 * t
  let M := memorySizeFactor a
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hn : memorySize k t < 2 ^ (M + s * 3) := calc
    _ ≤ M * h ^ 3 := memorySize_polynomial hsize
    _ < 2 ^ M * h ^ 3 := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos hp)
    _ = _ := by rw [pow_add (2 : ℕ) M (s * 3), pow_mul (2 : ℕ) s 3]
  have hw : (ordinalWidthWithWork (memorySize k t)).value ≤ M + s * 3 := by
    rw [ordinalWidthWithWork_value]
    exact Nat.clog_le_of_le_pow hn
  calc
    _ ≤ M + s * 3 + 1 := Nat.add_le_add_right hw _
    _ ≤ M * (s + 1) + (s + 1) * 3 + 1 * (s + 1) := Nat.add_le_add
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    _ = _ := by change _ = (M + 4) * (s + 1); ring

private abbrev memoryFillFactor (a : ℕ) :=
  inputReaderPreparationConstant a +
    (memorySizeFactor a + 1) * (2440 * memoryWidthFactor a ^ 2 + inputReaderPortConstant a)

private theorem bitMemoryWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    bitMemoryWork k t ≤ memoryFillFactor a * (2 ^ (8 * t)) ^ 5 := by
  let h := 2 ^ (8 * t)
  let s := 8 * t
  let M := memorySizeFactor a
  let W := memoryWidthFactor a
  let z := (ordinalWidthWithWork (memorySize k t)).value + 1
  have hw : z ^ 2 ≤ W ^ 2 * h ^ 2 := calc
    _ ≤ (W * (s + 1)) ^ 2 := Nat.pow_le_pow_left (memoryWidth_le hsize) 2
    _ = W ^ 2 * (s + 1) ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ ((seedWidth_sq_le t).trans (Nat.le_self_pow (by decide) _))
  have hRead : inputReaderPortWork k t ≤ inputReaderPortConstant a * h ^ 2 :=
    inputReaderPortWork_polynomial hsize
  have hCursor : ordinalReadWork 0 (memorySize k t) ≤ 1600 * z ^ 2 :=
    ordinalReadWork_width_le _
  calc
    _ ≤ inputReaderPreparationConstant a * h ^ 5 +
        ((M + 1) * h ^ 3) * (840 * (W ^ 2 * h ^ 2) + inputReaderPortConstant a * h ^ 2 + 1600 * (W ^ 2 * h ^ 2)) :=
      Nat.add_le_add (inputReaderPreparationWork_polynomial hsize)
        (Nat.mul_le_mul (memoryCount_le hsize) (Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left 840 hw) hRead) (hCursor.trans (Nat.mul_le_mul_left _ hw))))
    _ = _ := by dsimp only [memoryFillFactor, M, W]; ring

private abbrev memoryReadFactor (a : ℕ) :=
  864 * memoryWidthFactor a ^ 2 + 28 * memoryWidthFactor a * (memorySizeFactor a + 1) + 1

private theorem memoryReadWork_width {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    memoryReadWork k t ≤ memoryReadFactor a * ((2 ^ (8 * t)) ^ 3 * (8 * t + 1)) := by
  let h := 2 ^ (8 * t)
  let w := 8 * t + 1
  let W := memoryWidthFactor a
  let M := memorySizeFactor a
  let z := (ordinalWidthWithWork (memorySize k t)).value + 1
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hw : w ^ 2 ≤ h ^ 3 * w := by
    rw [pow_two]
    apply Nat.mul_le_mul_right
    exact (show w ≤ h from Nat.lt_two_pow_self).trans (Nat.le_self_pow (by decide) h)
  have hz : z ^ 2 ≤ W ^ 2 * (h ^ 3 * w) := calc
    _ ≤ (W * w) ^ 2 := Nat.pow_le_pow_left (memoryWidth_le hsize) 2
    _ = W ^ 2 * w ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ hw
  have hRead : 28 * z * (memorySize k t + 1) ≤ 28 * (W * w) * ((M + 1) * h ^ 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (memoryWidth_le hsize)) (memoryCount_le hsize)
  have hpos : 1 ≤ h ^ 3 * w := Nat.mul_pos (Nat.pow_pos hp) (Nat.succ_pos _)
  calc
    _ ≤ 864 * (W ^ 2 * (h ^ 3 * w)) + 28 * (W * w) * ((M + 1) * h ^ 3) + 1 * (h ^ 3 * w) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hz) hRead) (by simpa only [Nat.one_mul] using hpos)
    _ = _ := by dsimp only [memoryReadFactor, W, M]; ring

private abbrev formulaScanFactor (a : ℕ) := (a + 1) * (21 + 14 * a) * memoryReadFactor a

/-- Constant for evaluating formulas with sequential reads and packing their results. -/
def memoryScanConstant (a : ℕ) : ℕ := formulaScanFactor a + addressPackingConstant a

theorem memoryAddressWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) :
    let h := 2 ^ (8 * t)
    let bound := memoryScanConstant a * h ^ 7
    memoryOutputWork tables x y multiplyFormula ≤ bound ∧
      memoryOutputWork tables x x invertFormula ≤ bound := by
  let h := 2 ^ (8 * t)
  let w := 8 * t + 1
  let C := (a + 1) * (21 + 14 * a)
  let R := memoryReadFactor a
  obtain ⟨hm, hi⟩ := addressOperationWork_width hsize
  have hr : memoryReadWork k t ≤ R * (h ^ 3 * w) := memoryReadWork_width hsize
  have hcombine : (C * (h ^ 3 * w)) * (R * (h ^ 3 * w)) ≤ formulaScanFactor a * h ^ 7 := calc
    _ = formulaScanFactor a * h ^ 6 * w ^ 2 := by dsimp only [formulaScanFactor, C, R]; ring
    _ ≤ formulaScanFactor a * h ^ 6 * h := Nat.mul_le_mul_left _ (seedWidth_sq_le t)
    _ = _ := by simp only [pow_succ h 6, Nat.mul_assoc]
  have hp : addressPackingWork k t ≤ addressPackingConstant a * h ^ 7 :=
    (addressPackingWork_polynomial hsize).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)))
  simpa only [memoryScanConstant, Nat.add_mul] using And.intro
    ((memoryOutputWork_le tables x y _).trans (Nat.add_le_add ((Nat.mul_le_mul hm hr).trans hcombine) hp))
    ((memoryOutputWork_le tables x x _).trans (Nat.add_le_add ((Nat.mul_le_mul hi hr).trans hcombine) hp))

/-- Constant for preparing and using the memory of a packed address operation. -/
def memoryOperationConstant (a : ℕ) : ℕ := memoryLayoutConstant a + (memoryFillFactor a + memoryScanConstant a)

theorem memoryOperationWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) :
    let bound := memoryOperationConstant a * (2 ^ (8 * t)) ^ 7
    memoryOperationWork tables x y multiplyFormula ≤ bound ∧
      memoryOperationWork tables x x invertFormula ≤ bound := by
  let h := 2 ^ (8 * t)
  have hp : 0 < h := Nat.pow_pos (by decide)
  have hLayout : memoryLayoutWork k t ≤ memoryLayoutConstant a * h ^ 7 :=
    (memoryLayoutWork_polynomial hsize).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))
  have hFill : bitMemoryWork k t ≤ memoryFillFactor a * h ^ 7 :=
    (bitMemoryWork_polynomial hsize).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))
  obtain ⟨hm, hi⟩ := memoryAddressWork_polynomial hsize tables x y
  have bound (y : ExtensionAddress k t) (operation : AddressBit k t → BinaryFormula (Input k t))
      (he : memoryOutputWork tables x y operation ≤ memoryScanConstant a * h ^ 7) :
      memoryOperationWork tables x y operation ≤ memoryOperationConstant a * h ^ 7 := by
    let layout := (prepareMemoryLayoutWithWork k t).value
    have hw := (buildBitMemoryUsingLayoutWithWork_work_le layout tables x y).trans hFill
    simp only [memoryOperationWork, evaluateMemoryOperationWithWork, Counted.bind_work,
      buildBitMemoryUsingLayoutWithWork_value]
    change memoryLayoutWork k t + ((buildBitMemoryUsingLayoutWithWork layout tables x y).work +
      memoryOutputWork tables x y operation) ≤ _
    simpa only [memoryOperationConstant, Nat.add_mul] using Nat.add_le_add hLayout (Nat.add_le_add hw he)
  exact ⟨bound y multiplyFormula hm, bound x invertFormula hi⟩

end QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic
