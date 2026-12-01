import QLDPCEncoding.CayleyEdgeCoordinates
import QLDPCEncoding.CongruenceSeedLabelAddresses

/-!
# Indexed edge-code preprocessing for the congruence seed

Number the edges and the checks by a label and a congruence address. All
incidence tests use the address arithmetic. The resulting binary rows
agree with the rows of the Cayley edge code. The resulting basis gives
evaluation labels and arithmetic on packed extension addresses.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress

open BinaryKernelElimination

variable {a c t : ℕ}

def edgeOrdinals (a t : ℕ) : Fin (a * 2 ^ (8 * t)) ≃ Fin a × Ordinal t :=
  finProdFinEquiv.symm

def checkOrdinals (c t : ℕ) : Fin (2 * (c * 2 ^ (8 * t))) ≃ Bool × Fin c × Ordinal t :=
  finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (edgeOrdinals c t))

def edgeAddresses (a t : ℕ) : Fin (a * 2 ^ (8 * t)) ≃ Fin a × Group (Fin 3) t :=
  (edgeOrdinals a t).trans ((Equiv.refl (Fin a)).prodCongr (ordinalEquiv t))

def checkAddresses (c t : ℕ) :
    Fin (2 * (c * 2 ^ (8 * t))) ≃ Bool × Fin c × Group (Fin 3) t :=
  (checkOrdinals c t).trans ((Equiv.refl Bool).prodCongr
    ((Equiv.refl (Fin c)).prodCongr (ordinalEquiv t)))

private def localEdgeOrdinal (s : Fin a → Ordinal t) (side : Bool) (g : Ordinal t)
    (i : Fin a) : Ordinal t :=
  if side then ordinalMultiply g (ordinalInvert (s i)) else g

private theorem ordinalEquiv_localEdgeOrdinal (s : Fin a → Ordinal t)
    (side : Bool) (g : Ordinal t) (i : Fin a) :
    ordinalEquiv t (localEdgeOrdinal s side g i) =
      if side then ordinalEquiv t g * (ordinalEquiv t (s i))⁻¹ else ordinalEquiv t g := by
  cases side <;> simp [localEdgeOrdinal, ordinalEquiv_multiply, ordinalEquiv_invert]

def rowBits (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)
    (i : Fin (2 * (c * 2 ^ (8 * t)))) : Word (a * 2 ^ (8 * t)) :=
  let r := checkOrdinals c t i
  Vector.ofFn fun j =>
    let e := edgeOrdinals a t j
    if e.2 = localEdgeOrdinal s r.1 r.2.2 e.1 then P r.2.1 e.1 else 0

theorem rowBits_eq (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)
    (i : Fin (2 * (c * 2 ^ (8 * t)))) :
    rowBits s P i = CayleyEdgeCoordinates.row (edgeAddresses a t)
      (fun j => ordinalEquiv t (s j)) P (checkAddresses c t i) := by
  apply Vector.ext
  intro j hj
  simp only [rowBits, CayleyEdgeCoordinates.row, Vector.getElem_ofFn]
  let r := checkOrdinals c t i
  let e := edgeOrdinals a t ⟨j, hj⟩
  change (if e.2 = localEdgeOrdinal s r.1 r.2.2 e.1 then P r.2.1 e.1 else 0) =
    (if ordinalEquiv t e.2 =
      (if r.1 then ordinalEquiv t r.2.2 * (ordinalEquiv t (s e.1))⁻¹
        else ordinalEquiv t r.2.2) then P r.2.1 e.1 else 0)
  rw [← ordinalEquiv_localEdgeOrdinal s]
  simp only [(ordinalEquiv t).injective.eq_iff]

def checkRows (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    List (Word (a * 2 ^ (8 * t))) :=
  (List.finRange (2 * (c * 2 ^ (8 * t)))).map (rowBits s P)

theorem checkRows_eq (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    checkRows s P = CayleyEdgeCoordinates.rows (edgeAddresses a t) (checkAddresses c t)
      (fun j => ordinalEquiv t (s j)) P := by
  unfold checkRows CayleyEdgeCoordinates.rows
  apply List.map_congr_left
  intro i _
  exact rowBits_eq s P i

def basisTable (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    State (a * 2 ^ (8 * t)) :=
  kernelColumns (checkRows s P)

theorem basisTable_eq (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit) :
    basisTable s P = CayleyEdgeCoordinates.table (edgeAddresses a t) (checkAddresses c t)
      (fun j => ordinalEquiv t (s j)) P := by
  rw [basisTable, CayleyEdgeCoordinates.table, checkRows_eq]

private def shiftIndex (h : Ordinal t) (i : Fin (a * 2 ^ (8 * t))) :
    Fin (a * 2 ^ (8 * t)) :=
  let e := edgeOrdinals a t i
  (edgeOrdinals a t).symm (e.1, ordinalMultiply h e.2)

def evaluationAddress (data : State (a * 2 ^ (8 * t))) (e : Fin a × Ordinal t) :
    Word data.size :=
  let j := (edgeOrdinals a t).symm e
  Vector.ofFn fun i => word data.columns[i.val] j

/-- A row of the action on dual coordinates for one seed translation. -/
def shiftRow (data : State (a * 2 ^ (8 * t))) (h : Ordinal t) (i : Fin data.size) :
    Word data.size :=
  (data.free.map (shiftIndex (a := a) h)).map fun j => word data.columns[i.val] j

private def shiftWord (data : State (a * 2 ^ (8 * t))) (h : Ordinal t) (u : Word data.size) :
    Word data.size :=
  let shifted := data.free.map (shiftIndex (a := a) h)
  Vector.ofFn fun i => pairing (shifted.map fun j => word data.columns[i.val] j) u

abbrev ExtensionAddress (k t : ℕ) := Word k × Ordinal t

def multiplyExtension (data : State (a * 2 ^ (8 * t)))
    (x y : ExtensionAddress data.size t) : ExtensionAddress data.size t :=
  let shifted := shiftWord (a := a) data x.2 y.1
  (Vector.ofFn (fun i => word x.1 i + word shifted i), ordinalMultiply x.2 y.2)

def invertExtension (data : State (a * 2 ^ (8 * t))) (x : ExtensionAddress data.size t) :
    ExtensionAddress data.size t :=
  let h := ordinalInvert x.2
  (shiftWord (a := a) data h x.1, h)

theorem multiplyExtension_dualBit (data : State (a * 2 ^ (8 * t)))
    (x y : ExtensionAddress data.size t) (i : Fin data.size) :
    word (multiplyExtension data x y).1 i = word x.1 i + pairing (shiftRow data x.2 i) y.1 := by
  simp [multiplyExtension, shiftWord, shiftRow, word]

theorem invertExtension_dualBit (data : State (a * 2 ^ (8 * t)))
    (x : ExtensionAddress data.size t) (i : Fin data.size) :
    word (invertExtension data x).1 i = pairing (shiftRow data (ordinalInvert x.2) i) x.1 := by
  simp [invertExtension, shiftWord, shiftRow, word]

private def unitOrdinal (t : ℕ) : Ordinal t :=
  (ordinalEquiv t).symm 1

private theorem ordinalEquiv_unitOrdinal (t : ℕ) : ordinalEquiv t (unitOrdinal t) = 1 :=
  Equiv.apply_symm_apply _ _

def lazyGeneratorAddress (data : State (a * 2 ^ (8 * t))) (s : Fin a → Ordinal t)
    (i : Bool × Bool × Fin a) : ExtensionAddress data.size t :=
  if i.1 then
    if i.2.1 then (evaluationAddress data (i.2.2, unitOrdinal t), unitOrdinal t)
    else (Vector.replicate data.size 0, s i.2.2)
  else (Vector.replicate data.size 0, unitOrdinal t)

def amplifiedGeneratorAddress (data : State (a * 2 ^ (8 * t))) (s : Fin a → Ordinal t)
    (k m : ℕ) (i : Bool × (Fin (m + 1) × WalkPowerLabel (Bool × Bool × Fin a) k)) :
    ExtensionAddress data.size t :=
  pairedAddress (multiplyExtension (a := a) data) (invertExtension (a := a) data)
    (lazyGeneratorAddress data s) k m i

private def wordEquiv (k : ℕ) : Word k ≃ Bits (Fin k) where
  toFun := word
  invFun := Vector.ofFn
  left_inv u := by
    apply Vector.ext
    intro i hi
    simp [word]
  right_inv f := by
    funext i
    simp [word]

def extensionOrdinal (k t : ℕ) : Fin (2 ^ (k + 8 * t)) ≃ ExtensionAddress k t :=
  let bits : Word k ≃ Fin (2 ^ k) := (wordEquiv k).trans finFunctionFinEquiv
  (finCongr (pow_add 2 k (8 * t))).trans
    (finProdFinEquiv.symm.trans (bits.symm.prodCongr (Equiv.refl (Ordinal t))))

private def unpackAddress (k t : ℕ) :
    ExtensionAddress k t ≃ Bits (Fin k) × Group (Fin 3) t :=
  (wordEquiv k).prodCongr (ordinalEquiv t)

namespace Ordered

variable {A : Type*} (order : Fin a ≃ A)

/-- The seed basis table uses the fixed order of the amplified labels. -/
def basisTable (s : A → Ordinal t) (P : Matrix (Fin c) A Bit) : State (a * 2 ^ (8 * t)) :=
  SLThreeAddress.basisTable (s ∘ order) (P.submatrix id order)

private def edges : Fin (a * 2 ^ (8 * t)) ≃ A × Group (Fin 3) t :=
  (edgeAddresses a t).trans (order.prodCongr (Equiv.refl _))

private def lazyAddress (data : State (a * 2 ^ (8 * t))) (s : A → Ordinal t)
    (i : Bool × Bool × A) : ExtensionAddress data.size t :=
  lazyGeneratorAddress data (s ∘ order) (i.1, i.2.1, order.symm i.2.2)

/-- The amplified walk retains its original label types. -/
def amplifiedAddress (data : State (a * 2 ^ (8 * t))) (s : A → Ordinal t)
    (k m : ℕ) (i : Bool × (Fin (m + 1) × WalkPowerLabel (Bool × Bool × A) k)) :
    ExtensionAddress data.size t :=
  pairedAddress (multiplyExtension (a := a) data) (invertExtension (a := a) data)
    (lazyAddress order data s) k m i

section Comparison

variable [Fintype A] [DecidableEq A] [Fintype (Group (Fin 3) t)]
variable (s : A → Ordinal t) (P : Matrix (Fin c) A Bit)

local notation "labels" => (fun j => ordinalEquiv t (s j))
local notation "edgeOrder" => edges (t := t) order
local notation "checks" => checkAddresses c t
local notation "table" => CayleyEdgeCoordinates.table edgeOrder checks labels P
local notation "coordinates" => CayleyEdgeCoordinates.extensionEquiv edgeOrder checks labels P

omit [Fintype A] [DecidableEq A] [Fintype (Group (Fin 3) t)] in
private theorem basisTable_eq : basisTable order s P = table := by
  rw [basisTable, SLThreeAddress.basisTable_eq]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype (Group (Fin 3) t)] in
private theorem shiftIndex_eq (h : Ordinal t) (i : Fin (a * 2 ^ (8 * t))) :
    shiftIndex (a := a) h i = (edgeOrder).symm
      ((edgeOrder i).1, ordinalEquiv t h * (edgeOrder i).2) := by
  apply (edgeOrder).injective
  simp [edges, edgeAddresses, shiftIndex, ordinalEquiv_multiply]

theorem word_evaluationAddress (e : Fin a × Ordinal t) :
    word (evaluationAddress table e) = CayleyEdgeCoordinates.dualCoordinates edgeOrder checks labels P
      (cayleyEdgeEvaluation labels (Matrix.toLin' P) (order e.1) (ordinalEquiv t e.2)) := by
  funext i
  rw [CayleyEdgeCoordinates.dualCoordinates_evaluation
    (e := (order e.1, ordinalEquiv t e.2))]
  simp [evaluationAddress, word, edges, edgeAddresses]

omit [Fintype A] [DecidableEq A] [Fintype (Group (Fin 3) t)] in
private theorem word_shiftWord (h : Ordinal t) (u : Word (table).size) :
    word (shiftWord (a := a) table h u) =
      (CayleyEdgeCoordinates.shiftMatrix edgeOrder checks labels P (ordinalEquiv t h)).mulVec (word u) := by
  funext i
  simp only [shiftWord, word, Vector.getElem_ofFn, pairing_eq_check]
  change (∑ j, word (((table).free.map (shiftIndex (a := a) h)).map
    (fun p => word (table).columns[i.val] p)) j * word u j) = _
  change _ = ∑ j, CayleyEdgeCoordinates.shiftMatrix edgeOrder checks labels P (ordinalEquiv t h) i j *
    word u j
  apply Finset.sum_congr rfl
  intro j _
  rw [word, Vector.getElem_map, Vector.getElem_map, shiftIndex_eq order]
  rfl

/-- A packed address consists of the computed dual bits and the ordinal of the seed element. -/
private def extensionAddressEquiv (data : State (a * 2 ^ (8 * t))) (hdata : data = table) :
    CayleyEdgeExtension labels (Matrix.toLin' P) ≃ ExtensionAddress data.size t := by
  subst data
  exact (coordinates).trans (unpackAddress _ t).symm

private theorem extensionAddressEquiv_multiply (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (x y : CayleyEdgeExtension labels (Matrix.toLin' P)) :
    extensionAddressEquiv order s P data hdata (x * y) = multiplyExtension (a := a) data
      (extensionAddressEquiv order s P data hdata x) (extensionAddressEquiv order s P data hdata y) := by
  subst data
  let equiv := extensionAddressEquiv order s P table rfl
  let d := equiv x
  let e := equiv y
  have hx : unpackAddress (table).size t d = coordinates x := Equiv.apply_symm_apply _ _
  have hy : unpackAddress (table).size t e = coordinates y := Equiv.apply_symm_apply _ _
  have hxy : unpackAddress (table).size t (equiv (x * y)) = coordinates (x * y) :=
    Equiv.apply_symm_apply _ _
  apply (unpackAddress (table).size t).injective
  change unpackAddress (table).size t (equiv (x * y)) =
    unpackAddress (table).size t (multiplyExtension (a := a) table d e)
  rw [hxy, CayleyEdgeCoordinates.extensionEquiv_mul]
  have hxL : word d.1 = CayleyEdgeCoordinates.dualCoordinates edgeOrder checks labels P x.left :=
    congrArg Prod.fst hx
  have hyL : word e.1 = CayleyEdgeCoordinates.dualCoordinates edgeOrder checks labels P y.left :=
    congrArg Prod.fst hy
  have hxR : ordinalEquiv t d.2 = x.right := congrArg Prod.snd hx
  have hyR : ordinalEquiv t e.2 = y.right := congrArg Prod.snd hy
  apply Prod.ext
  · funext i
    change _ = word (Vector.ofFn (fun j => word d.1 j + word (shiftWord (a := a) table d.2 e.1) j)) i
    rw [word, Vector.getElem_ofFn, word_shiftWord, hxL, hyL, hxR]
    rfl
  · change x.right * y.right = ordinalEquiv t (ordinalMultiply d.2 e.2)
    rw [ordinalEquiv_multiply, hxR, hyR]

private theorem extensionAddressEquiv_invert (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (x : CayleyEdgeExtension labels (Matrix.toLin' P)) :
    extensionAddressEquiv order s P data hdata x⁻¹ =
      invertExtension (a := a) data (extensionAddressEquiv order s P data hdata x) := by
  subst data
  let equiv := extensionAddressEquiv order s P table rfl
  let d := equiv x
  have hx : unpackAddress (table).size t d = coordinates x := Equiv.apply_symm_apply _ _
  have hxi : unpackAddress (table).size t (equiv x⁻¹) = coordinates x⁻¹ :=
    Equiv.apply_symm_apply _ _
  have hxL : word d.1 = CayleyEdgeCoordinates.dualCoordinates edgeOrder checks labels P x.left :=
    congrArg Prod.fst hx
  have hxR : ordinalEquiv t d.2 = x.right := congrArg Prod.snd hx
  apply (unpackAddress (table).size t).injective
  change unpackAddress (table).size t (equiv x⁻¹) =
    unpackAddress (table).size t (invertExtension (a := a) table d)
  rw [hxi, CayleyEdgeCoordinates.extensionEquiv_inv]
  apply Prod.ext
  · change _ = word (shiftWord (a := a) table (ordinalInvert d.2) d.1)
    rw [word_shiftWord, ordinalEquiv_invert, hxR, hxL]
  · change x.right⁻¹ = ordinalEquiv t (ordinalInvert d.2)
    rw [ordinalEquiv_invert, hxR]

private theorem extensionAddressEquiv_generator (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (i : Bool × Bool × A) :
    extensionAddressEquiv order s P data hdata (cayleyExtensionLazyGenerator labels (Matrix.toLin' P) i) =
      lazyAddress order data s i := by
  subst data
  let U := unpackAddress (table).size t
  have hplain (u : Ordinal t) :
      coordinates (SemidirectProduct.inr (ordinalEquiv t u)) =
        U (Vector.replicate (table).size 0, u) := by
    apply Prod.ext
    · funext j
      change 0 = word (Vector.replicate (table).size 0) j
      simp [word]
    · rfl
  have hunit : coordinates 1 = U (Vector.replicate (table).size 0, unitOrdinal t) := by
    simpa only [ordinalEquiv_unitOrdinal, map_one] using hplain (unitOrdinal t)
  have htoggle (j : A) :
      coordinates (SemidirectProduct.inl (cayleyEdgeEvaluation labels (Matrix.toLin' P) j 1)) =
        U (evaluationAddress table (order.symm j, unitOrdinal t), unitOrdinal t) := by
    apply Prod.ext
    · change CayleyEdgeCoordinates.dualCoordinates edgeOrder checks labels P
        (cayleyEdgeEvaluation labels (Matrix.toLin' P) j 1) =
          word (evaluationAddress table (order.symm j, unitOrdinal t))
      rw [word_evaluationAddress, order.apply_symm_apply, ordinalEquiv_unitOrdinal]
    · exact (ordinalEquiv_unitOrdinal t).symm
  apply U.injective
  change U (U.symm (coordinates (cayleyExtensionLazyGenerator labels (Matrix.toLin' P) i))) =
    U (lazyAddress order table s i)
  rw [Equiv.apply_symm_apply]
  rcases i with ⟨b, side, j⟩
  cases b with
  | false => exact hunit
  | true =>
    cases side with
    | false =>
      change coordinates (SemidirectProduct.inr (ordinalEquiv t (s j))) =
        U (Vector.replicate _ 0, s (order (order.symm j)))
      simpa only [Equiv.apply_symm_apply] using hplain (s j)
    | true => exact htoggle j

private theorem extensionAddressEquiv_amplifiedGenerator (data : State (a * 2 ^ (8 * t)))
    (hdata : data = table) (k m : ℕ)
    (i : Bool × (Fin (m + 1) × WalkPowerLabel (Bool × Bool × A) k)) :
    extensionAddressEquiv order s P data hdata
      ((pairedPowerLabels (cayleyExtensionLazyGenerator labels (Matrix.toLin' P)) k m).generator i) =
        amplifiedAddress order data s k m i := by
  let E := extensionAddressEquiv order s P data hdata
  have hm x y : E.symm (multiplyExtension (a := a) data x y) = E.symm x * E.symm y := by
    apply E.injective
    change E (E.symm _) = extensionAddressEquiv order s P data hdata (E.symm x * E.symm y)
    rw [Equiv.apply_symm_apply, extensionAddressEquiv_multiply]
    exact congrArg₂ (multiplyExtension (a := a) data)
      (E.apply_symm_apply x).symm (E.apply_symm_apply y).symm
  have hi x : E.symm (invertExtension (a := a) data x) = (E.symm x)⁻¹ := by
    apply E.injective
    change E (E.symm _) = extensionAddressEquiv order s P data hdata (E.symm x)⁻¹
    rw [Equiv.apply_symm_apply, extensionAddressEquiv_invert]
    exact congrArg (invertExtension (a := a) data) (E.apply_symm_apply x).symm
  have hs : (fun j => E.symm (lazyAddress order data s j)) =
      cayleyExtensionLazyGenerator labels (Matrix.toLin' P) := by
    funext j
    apply E.injective
    exact (E.apply_symm_apply _).trans (extensionAddressEquiv_generator order s P data hdata j).symm
  apply E.symm.injective
  change E.symm (E _) = E.symm (pairedAddress (multiplyExtension (a := a) data)
    (invertExtension (a := a) data) (lazyAddress order data s) k m i)
  rw [Equiv.symm_apply_apply, pairedAddress_eq _ _ _ _ hm hi, hs]

/-- Decode the table and arithmetic used by the executable seed preprocessing. -/
def decode : ExtensionAddress (basisTable order s P).size t ≃
    CayleyEdgeExtension labels (Matrix.toLin' P) :=
  (extensionAddressEquiv order s P (basisTable order s P) (basisTable_eq order s P)).symm

theorem decode_multiply (x y : ExtensionAddress (basisTable order s P).size t) :
    decode order s P (multiplyExtension (basisTable order s P) x y) =
      decode order s P x * decode order s P y := by
  let data := basisTable order s P
  let E := extensionAddressEquiv order s P data (basisTable_eq order s P)
  change E.symm (multiplyExtension data x y) = E.symm x * E.symm y
  apply E.injective
  have h : E (E.symm x * E.symm y) = multiplyExtension data (E (E.symm x)) (E (E.symm y)) :=
    extensionAddressEquiv_multiply order s P data (basisTable_eq order s P) _ _
  simpa only [Equiv.apply_symm_apply] using h.symm

theorem decode_invert (x : ExtensionAddress (basisTable order s P).size t) :
    decode order s P (invertExtension (basisTable order s P) x) = (decode order s P x)⁻¹ := by
  let data := basisTable order s P
  let E := extensionAddressEquiv order s P data (basisTable_eq order s P)
  change E.symm (invertExtension data x) = (E.symm x)⁻¹
  apply E.injective
  have h : E ((E.symm x)⁻¹) = invertExtension data (E (E.symm x)) :=
    extensionAddressEquiv_invert order s P data (basisTable_eq order s P) _
  simpa only [Equiv.apply_symm_apply] using h.symm

theorem decode_amplified (k m : ℕ)
    (i : Bool × (Fin (m + 1) × WalkPowerLabel (Bool × Bool × A) k)) :
    decode order s P (amplifiedAddress order (basisTable order s P) s k m i) =
      (pairedPowerLabels (cayleyExtensionLazyGenerator labels (Matrix.toLin' P)) k m).generator i := by
  let data := basisTable order s P
  let E := extensionAddressEquiv order s P data (basisTable_eq order s P)
  apply E.injective
  exact (E.apply_symm_apply _).trans
    (extensionAddressEquiv_amplifiedGenerator order s P data (basisTable_eq order s P) k m i).symm

end Comparison

end Ordered

section FinLabels

variable [Fintype (Group (Fin 3) t)]
variable (s : Fin a → Ordinal t) (P : Matrix (Fin c) (Fin a) Bit)

local notation "labels" => (fun j => ordinalEquiv t (s j))
local notation "table" => CayleyEdgeCoordinates.table (edgeAddresses a t) (checkAddresses c t) labels P
local notation "reflOrder" => Equiv.refl (Fin a)

theorem word_evaluationAddress (e : Fin a × Ordinal t) :
    word (evaluationAddress table e) =
      CayleyEdgeCoordinates.dualCoordinates (edgeAddresses a t) (checkAddresses c t) labels P
        (cayleyEdgeEvaluation labels (Matrix.toLin' P) e.1 (ordinalEquiv t e.2)) :=
  Ordered.word_evaluationAddress reflOrder s P e

/-- A packed address consists of the computed dual bits and the ordinal of the seed element. -/
def extensionAddressEquiv (data : State (a * 2 ^ (8 * t))) (hdata : data = table) :
    CayleyEdgeExtension labels (Matrix.toLin' P) ≃ ExtensionAddress data.size t :=
  Ordered.extensionAddressEquiv reflOrder s P data hdata

/-- The increasing integer addresses enumerate every element of the extension once. -/
def extensionOrdinalEquiv (data : State (a * 2 ^ (8 * t))) (hdata : data = table) :
    Fin (2 ^ (data.size + 8 * t)) ≃ CayleyEdgeExtension labels (Matrix.toLin' P) :=
  (extensionOrdinal data.size t).trans (extensionAddressEquiv s P data hdata).symm

theorem extensionAddressEquiv_multiply (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (x y : CayleyEdgeExtension labels (Matrix.toLin' P)) :
    extensionAddressEquiv s P data hdata (x * y) = multiplyExtension data
      (extensionAddressEquiv s P data hdata x) (extensionAddressEquiv s P data hdata y) :=
  Ordered.extensionAddressEquiv_multiply reflOrder s P data hdata x y

theorem extensionAddressEquiv_invert (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (x : CayleyEdgeExtension labels (Matrix.toLin' P)) :
    extensionAddressEquiv s P data hdata x⁻¹ =
      invertExtension data (extensionAddressEquiv s P data hdata x) :=
  Ordered.extensionAddressEquiv_invert reflOrder s P data hdata x

theorem extensionAddressEquiv_generator (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (i : Bool × Bool × Fin a) :
    extensionAddressEquiv s P data hdata (cayleyExtensionLazyGenerator labels (Matrix.toLin' P) i) =
      lazyGeneratorAddress data s i :=
  Ordered.extensionAddressEquiv_generator reflOrder s P data hdata i

theorem extensionAddressEquiv_amplifiedGenerator (data : State (a * 2 ^ (8 * t))) (hdata : data = table)
    (k m : ℕ) (i : Bool × (Fin (m + 1) × WalkPowerLabel (Bool × Bool × Fin a) k)) :
    extensionAddressEquiv s P data hdata
      ((pairedPowerLabels (cayleyExtensionLazyGenerator labels (Matrix.toLin' P)) k m).generator i) =
        amplifiedGeneratorAddress data s k m i :=
  Ordered.extensionAddressEquiv_amplifiedGenerator reflOrder s P data hdata k m i

end FinLabels

end QLDPCEncoding.CongruenceSeed.SLThreeAddress
