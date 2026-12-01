import QLDPCEncoding.CongruenceCompilerSizes
import QLDPCEncoding.CongruenceEnumerationWork
import QLDPCEncoding.OrdinalTableWork

/-!
# Constructing the packed address formulas

A binary cursor enumerates the terms of each dot product and the rows
and fields of each lookup. The builder decodes the product keys once
per row and stores the formulas in two ordered output arrays.
-/

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic

open BinaryWordWork

private abbrev FormulaTerm (I : Type) := BinaryFormula I × BinaryFormula I

namespace Construction

variable {I P : Type} {n w : ℕ}

def xor (cost : ℕ) (x y : Counted (BinaryFormula I)) : Counted (BinaryFormula I) :=
  ⟨.xor x.value y.value, x.work + y.work + cost⟩

def dot (cost : ℕ) : List (FormulaTerm I) → Counted (BinaryFormula I)
  | [] => ⟨.literal 0, cost⟩
  | p :: rest =>
    let tail := dot cost rest
    ⟨.xor (.and p.1 p.2) tail.value, tail.work + 2 * cost⟩

theorem dot_value (cost : ℕ) (terms : List (FormulaTerm I)) :
    (dot cost terms).value = BinaryFormula.dot terms := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [dot, BinaryFormula.dot, ih]

theorem dot_work (cost : ℕ) (terms : List (FormulaTerm I)) :
    (dot cost terms).work = cost * (2 * terms.length + 1) := by
  induction terms with
  | nil => simp [dot]
  | cons p rest ih =>
    simp only [dot, ih, List.length_cons]
    ring

def equal (cost : ℕ) : List (FormulaTerm I) → Counted (BinaryFormula I)
  | [] => ⟨.literal 1, cost⟩
  | p :: rest =>
    let tail := equal cost rest
    ⟨.and (.xor (.literal 1) (.xor p.1 p.2)) tail.value, tail.work + 4 * cost⟩

theorem equal_value (cost : ℕ) (terms : List (FormulaTerm I)) :
    (equal cost terms).value = BinaryFormula.equal terms := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [equal, BinaryFormula.equal, ih]

theorem equal_work (cost : ℕ) (terms : List (FormulaTerm I)) :
    (equal cost terms).work = cost * (4 * terms.length + 1) := by
  induction terms with
  | nil => simp [equal]
  | cons p rest ih =>
    simp only [equal, ih, List.length_cons]
    ring

def dotFn (cost : ℕ) (term : Fin n → Counted (FormulaTerm I)) : Counted (BinaryFormula I) :=
  Counted.listOfFnWithWork term >>= dot cost

theorem dotFn_value (cost : ℕ) (term : Fin n → Counted (FormulaTerm I)) :
    (dotFn cost term).value = BinaryFormula.dot ((List.finRange n).map fun i => (term i).value) := by
  simp only [dotFn, Counted.bind_value, Counted.listOfFnWithWork_value, dot_value, List.ofFn_eq_map]

theorem dotFn_work_le (cost : ℕ) (term : Fin n → Counted (FormulaTerm I)) (K : ℕ)
    (h : ∀ i, (term i).work ≤ K) :
    (dotFn cost term).work ≤ (n + 1) * (K + ordinalReadWork 0 n + 2 * cost) := by
  have hf : cost * (2 * n + 1) ≤ (n + 1) * (2 * cost) := calc
    _ ≤ cost * (2 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  calc
    _ ≤ (n + 1) * (K + ordinalReadWork 0 n) + (n + 1) * (2 * cost) := by
      simp only [dotFn, Counted.bind_work, dot_work, Counted.listOfFnWithWork_value, List.length_ofFn]
      exact Nat.add_le_add (Counted.listOfFnWithWork_work_le_read term K h) hf
    _ = _ := by simp only [Nat.mul_add]

def equalFn (cost : ℕ) (term : Fin n → Counted (FormulaTerm I)) : Counted (BinaryFormula I) :=
  Counted.listOfFnWithWork term >>= equal cost

theorem equalFn_value (cost : ℕ) (term : Fin n → Counted (FormulaTerm I)) :
    (equalFn cost term).value = BinaryFormula.equal ((List.finRange n).map fun i => (term i).value) := by
  simp only [equalFn, Counted.bind_value, Counted.listOfFnWithWork_value, equal_value, List.ofFn_eq_map]

theorem equalFn_work_le (cost : ℕ) (term : Fin n → Counted (FormulaTerm I)) (K : ℕ)
    (h : ∀ i, (term i).work ≤ K) :
    (equalFn cost term).work ≤ (n + 1) * (K + ordinalReadWork 0 n + 4 * cost) := by
  have hf : cost * (4 * n + 1) ≤ (n + 1) * (4 * cost) := calc
    _ ≤ cost * (4 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  calc
    _ ≤ (n + 1) * (K + ordinalReadWork 0 n) + (n + 1) * (4 * cost) := by
      simp only [equalFn, Counted.bind_work, equal_work, Counted.listOfFnWithWork_value, List.length_ofFn]
      exact Nat.add_le_add (Counted.listOfFnWithWork_work_le_read term K h) hf
    _ = _ := by simp only [Nat.mul_add]

def lookup (cost : ℕ) (key : Fin n → Counted P) (compareBit : P → Fin w → Counted (FormulaTerm I))
    (entry : P → Counted (BinaryFormula I)) : Counted (BinaryFormula I) :=
  dotFn cost fun i => do
    let p ← key i
    let matched ← equalFn cost (compareBit p)
    let out ← entry p
    pure (matched, out)

theorem lookup_value (cost : ℕ) (key : Fin n → Counted P)
    (compareBit : P → Fin w → Counted (FormulaTerm I)) (entry : P → Counted (BinaryFormula I)) :
    (lookup cost key compareBit entry).value =
      BinaryFormula.dot ((List.finRange n).map fun i =>
        (BinaryFormula.equal ((List.finRange w).map fun j => (compareBit (key i).value j).value),
          (entry (key i).value).value)) := by
  simp only [lookup, dotFn_value, Counted.bind_value, equalFn_value, Counted.pure_value]

theorem lookup_work_le (cost : ℕ) (key : Fin n → Counted P)
    (compareBit : P → Fin w → Counted (FormulaTerm I)) (entry : P → Counted (BinaryFormula I))
    (X Q V : ℕ) (hx : ∀ i, (key i).work ≤ X) (hq : ∀ p j, (compareBit p j).work ≤ Q)
    (hv : ∀ p, (entry p).work ≤ V) :
    (lookup cost key compareBit entry).work ≤
      (n + 1) * (X + ((w + 1) * (Q + ordinalReadWork 0 w + 4 * cost) + V) +
        ordinalReadWork 0 n + 2 * cost) :=
  dotFn_work_le _ _ _ (fun i => by
    simp only [Counted.bind_work, Counted.pure_work, Nat.add_zero]
    exact Nat.add_le_add (hx i) (Nat.add_le_add (equalFn_work_le cost _ Q (hq _)) (hv _)))

end Construction

variable {k t : ℕ}

private abbrev seedWidth (t : ℕ) := 8 * t
private abbrev seedSize (t : ℕ) := 2 ^ seedWidth t

/-- Charge for reading and writing a formula record with its packed port
fields, including a visit to the list cell during a reduction. -/
def formulaNodeWork (k t : ℕ) : ℕ := 2 * (4 + 2 * k + 3 * seedWidth t)

private abbrev Build (k t : ℕ) := Counted (BinaryFormula (Input k t))

private def buildInput (i : Input k t) : Build k t :=
  ⟨.input i, formulaNodeWork k t⟩

private def compareSeed (right : Bool) (x : Ordinal t) (j : Fin (seedWidth t)) :
    Counted (FormulaTerm (Input k t)) :=
  ⟨(.input (.seed right j), .literal (ordinalBits x j)),
    2 * formulaNodeWork k t + 4 * (seedWidth t + 1)⟩

private def comparePair (xy : Ordinal t × Ordinal t) (j : Fin (seedWidth t + seedWidth t)) :
    Counted (FormulaTerm (Input k t)) := do
  let i ← splitSumWithWork j
  match i with
  | .inl i => compareSeed false xy.1 i
  | .inr i => compareSeed true xy.2 i

private structure LookupSizes (t : ℕ) where
  order : ℕ
  pairs : ℕ
  order_eq : order = seedSize t
  pairs_eq : pairs = order * order

private def LookupSizes.reference (t : ℕ) : LookupSizes t :=
  ⟨seedSize t, seedSize t * seedSize t, rfl, rfl⟩

private theorem LookupSizes.eq_reference (sizes : LookupSizes t) : sizes = LookupSizes.reference t := by
  obtain ⟨order, pairs, ho, hp⟩ := sizes
  subst order
  subst pairs
  rfl

private def lookupSizesWithWork (t : ℕ) : Counted (LookupSizes t) :=
  let order := extensionCardinalityWithWork 0 t
  let pairs := multiplyNatWithWork order.value order.value
  ⟨⟨order.value, pairs.value, by rw [extensionCardinalityWithWork_value, Nat.zero_add],
    multiplyNatWithWork_value _ _⟩, order.work + pairs.work + 8⟩

private def seedLookup (sizes : LookupSizes t) (entry : Ordinal t → Build k t) : Build k t :=
  Construction.lookup (formulaNodeWork k t) (fun x : Fin sizes.order => pure (x.cast sizes.order_eq))
    (compareSeed false) entry

private def actionEntry (sizes : LookupSizes t) (inverse : Bool) (i j : Fin k) : Build k t :=
  seedLookup sizes (fun x => buildInput (.action inverse x i j))

private def actionProduct (sizes : LookupSizes t) (inverse right : Bool) (i : Fin k) : Build k t :=
  Construction.dotFn (formulaNodeWork k t) fun j => do
    let action ← actionEntry sizes inverse i j
    let dual ← buildInput (.dual right j)
    pure (action, dual)

private def splitPairWithWork (sizes : LookupSizes t) (p : Fin sizes.pairs) : Counted (Ordinal t × Ordinal t) :=
  (fun xy : Fin sizes.order × Fin sizes.order => (xy.1.cast sizes.order_eq, xy.2.cast sizes.order_eq)) <$>
    splitMeasuredWithWork (p.cast sizes.pairs_eq)

private def multiplyBuild (sizes : LookupSizes t) : AddressBit k t → Build k t
  | .inl i => Construction.xor (formulaNodeWork k t) (buildInput (.dual false i))
      (actionProduct sizes false true i)
  | .inr j => Construction.lookup (formulaNodeWork k t)
      (splitPairWithWork sizes) comparePair
      (fun xy => buildInput (.product xy.1 xy.2 j))

private def invertBuild (sizes : LookupSizes t) : AddressBit k t → Build k t
  | .inl i => actionProduct sizes true false i
  | .inr j => seedLookup sizes (fun x => buildInput (.inverse x j))

private theorem comparePair_value (xy : Ordinal t × Ordinal t) (j : Fin (seedWidth t + seedWidth t)) :
    (comparePair (k := k) xy j).value =
      ((finSumFinEquiv.symm j).elim (fun i => .input (.seed false i)) (fun i => .input (.seed true i)),
        .literal ((finSumFinEquiv.symm j).elim (ordinalBits xy.1) (ordinalBits xy.2))) := by
  simp only [comparePair, Counted.bind_value, splitSumWithWork_value]
  cases finSumFinEquiv.symm j <;> rfl

private theorem actionEntry_value (sizes : LookupSizes t) (inverse : Bool) (i j : Fin k) :
    (actionEntry sizes inverse i j).value =
      BinaryFormula.lookup ordinalBits (fun z => .input (.seed false z))
        (fun x => .input (.action inverse x i j)) := by
  rw [sizes.eq_reference, actionEntry, seedLookup, Construction.lookup_value]
  rfl

private theorem actionProduct_value (sizes : LookupSizes t) (inverse right : Bool) (i : Fin k) :
    (actionProduct sizes inverse right i).value =
      BinaryFormula.dot ((List.finRange k).map fun j =>
        (BinaryFormula.lookup ordinalBits (fun z => .input (.seed false z))
          (fun x => .input (.action inverse x i j)), .input (.dual right j))) := by
  simp only [actionProduct, Construction.dotFn_value, Counted.bind_value, Counted.pure_value,
    actionEntry_value, buildInput]

private theorem multiplyBuild_value (sizes : LookupSizes t) (i : AddressBit k t) :
    (multiplyBuild sizes i).value = multiplyFormula i := by
  cases i with
  | inl j =>
    change BinaryFormula.xor (.input (.dual false j)) (actionProduct sizes false true j).value = _
    rw [actionProduct_value]
    rfl
  | inr j =>
    rw [sizes.eq_reference]
    simp only [multiplyBuild, Construction.lookup_value, splitPairWithWork, LookupSizes.reference, Counted.map_value,
      splitMeasuredWithWork_value, Fin.cast_refl, id_eq, comparePair_value, buildInput]
    rfl

private theorem invertBuild_value (sizes : LookupSizes t) (i : AddressBit k t) :
    (invertBuild sizes i).value = invertFormula i := by
  cases i with
  | inl j => exact actionProduct_value sizes true false j
  | inr j =>
    rw [sizes.eq_reference, invertBuild, seedLookup, Construction.lookup_value]
    rfl

structure AddressFormulas (k t : ℕ) where
  multiply : AddressBit k t → BinaryFormula (Input k t)
  invert : AddressBit k t → BinaryFormula (Input k t)

private def storeFormulas (build : AddressBit k t → Build k t) :
    Counted (AddressBit k t → BinaryFormula (Input k t)) := do
  let dual ← Counted.vectorOfFnWithWork fun i => build (.inl i)
  let seed ← Counted.vectorOfFnWithWork fun i => build (.inr i)
  pure (Sum.elim (fun i => dual[i.val]) (fun i => seed[i.val]))

private theorem storeFormulas_value (build : AddressBit k t → Build k t) :
    (storeFormulas build).value = fun i => (build i).value := by
  funext i
  cases i <;> simp [storeFormulas]

def prepareAddressFormulasWithWork (k t : ℕ) : Counted (AddressFormulas k t) :=
  let sizes := lookupSizesWithWork t
  let mul := storeFormulas (multiplyBuild (k := k) sizes.value)
  let inv := storeFormulas (invertBuild (k := k) sizes.value)
  ⟨⟨mul.value, inv.value⟩, sizes.work + (mul.work + inv.work)⟩

theorem prepareAddressFormulasWithWork_value (k t : ℕ) :
    (prepareAddressFormulasWithWork k t).value = ⟨multiplyFormula, invertFormula⟩ := by
  simp only [prepareAddressFormulasWithWork, storeFormulas_value, multiplyBuild_value, invertBuild_value]

private abbrev nodeFactor (a : ℕ) := 2 * (7 + 2 * a)
private abbrev comparisonFactor (a : ℕ) := 240 + (2 * nodeFactor a + 4)
private abbrev lookupFactor (a : ℕ) :=
  2 * (240 + (2 * (comparisonFactor a + 6400 + 4 * nodeFactor a) + nodeFactor a) +
    6400 + 2 * nodeFactor a)

private theorem seedSize_pos (t : ℕ) : 0 < seedSize t := Nat.pow_pos (by decide)
private theorem seedWidth_succ_le (t : ℕ) : seedWidth t + 1 ≤ seedSize t := Nat.lt_two_pow_self

private theorem size_succ_le {n a t : ℕ} (hn : n ≤ a * seedSize t) : n + 1 ≤ (a + 1) * seedSize t := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hn (seedSize_pos t)

private theorem smallCursorWidth {n : ℕ} (hn : n ≤ seedSize t ^ 2) :
    (ordinalWidthWithWork n).value + 1 ≤ 2 * seedSize t := by
  have hpow : n < 2 ^ (seedWidth t * 2 + 1) := calc
    _ ≤ seedSize t ^ 2 := hn
    _ < seedSize t ^ 2 + seedSize t ^ 2 := Nat.lt_add_of_pos_right (Nat.pow_pos (seedSize_pos t))
    _ = _ := by
      rw [pow_succ (2 : ℕ) (seedWidth t * 2), pow_mul (2 : ℕ) (seedWidth t) 2]
      change seedSize t ^ 2 + seedSize t ^ 2 = seedSize t ^ 2 * 2
      ring
  have hclog : Nat.clog 2 (n + 1) ≤ seedWidth t * 2 + 1 := Nat.clog_le_of_le_pow hpow
  rw [ordinalWidthWithWork_value]
  have hs := seedWidth_succ_le t
  omega

private theorem formulaNodeWork_le {a : ℕ} (hsize : k ≤ a * seedSize t) :
    formulaNodeWork k t ≤ nodeFactor a * seedSize t := calc
  _ ≤ 2 * (4 * seedSize t + 2 * (a * seedSize t) + 3 * seedSize t) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ (seedSize_pos t)) (Nat.mul_le_mul_left _ hsize))
      (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)))
  _ = _ := by dsimp only [nodeFactor]; ring

private theorem compareSeed_work_le {a : ℕ} (hsize : k ≤ a * seedSize t)
    (right : Bool) (x : Ordinal t) (j : Fin (seedWidth t)) :
    (compareSeed (k := k) right x j).work ≤ (2 * nodeFactor a + 4) * seedSize t := calc
  _ ≤ 2 * (nodeFactor a * seedSize t) + 4 * seedSize t :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (formulaNodeWork_le hsize))
      (Nat.mul_le_mul_left _ (seedWidth_succ_le t))
  _ = _ := by ring

private theorem comparePair_work_le {a : ℕ} (hsize : k ≤ a * seedSize t)
    (xy : Ordinal t × Ordinal t) (j : Fin (seedWidth t + seedWidth t)) :
    (comparePair (k := k) xy j).work ≤ comparisonFactor a * seedSize t ^ 2 := by
  let h := seedSize t
  have hj : seedWidth t + seedWidth t + 1 ≤ 2 * h := by
    have hs := seedWidth_succ_le t
    omega
  have hsplit : (splitSumWithWork j).work ≤ 240 * h ^ 2 := calc
    _ ≤ 60 * (seedWidth t + seedWidth t + 1) ^ 2 := splitSumWithWork_work_le j
    _ ≤ 60 * (2 * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2)
    _ = _ := by ring
  have hfield : (match (splitSumWithWork j).value with
      | .inl i => compareSeed (k := k) false xy.1 i
      | .inr i => compareSeed (k := k) true xy.2 i).work ≤ (2 * nodeFactor a + 4) * h := by
    split <;> exact compareSeed_work_le hsize _ _ _
  calc
    _ ≤ 240 * h ^ 2 + (2 * nodeFactor a + 4) * h := Nat.add_le_add hsplit hfield
    _ ≤ 240 * h ^ 2 + (2 * nodeFactor a + 4) * h ^ 2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) _
    _ = _ := by dsimp only [comparisonFactor]; ring

private theorem lookup_polynomial {P : Type} {a n w p : ℕ}
    (hsize : k ≤ a * seedSize t) (hn : n ≤ seedSize t ^ p) (hp : p ≤ 2)
    (hw : w + 1 ≤ 2 * seedSize t)
    (key : Fin n → Counted P) (compareBit : P → Fin w → Counted (FormulaTerm (Input k t)))
    (entry : P → Build k t)
    (hx : ∀ i, (key i).work ≤ 240 * seedSize t ^ 2)
    (hq : ∀ x j, (compareBit x j).work ≤ comparisonFactor a * seedSize t ^ 2)
    (hv : ∀ x, (entry x).work ≤ nodeFactor a * seedSize t) :
    (Construction.lookup (formulaNodeWork k t) key compareBit entry).work ≤
      lookupFactor a * seedSize t ^ (p + 3) := by
  let h := seedSize t
  let D := nodeFactor a
  let Q := comparisonFactor a
  let C := formulaNodeWork k t
  have hpow (i j : ℕ) (hij : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right (seedSize_pos t) hij
  have h12 : h ≤ h ^ 2 := Nat.le_self_pow (by decide) _
  have h23 : h ^ 2 ≤ h ^ 3 := hpow 2 3 (by decide)
  have hNode : C ≤ D * h := formulaNodeWork_le hsize
  have hCols : ordinalReadWork 0 w ≤ 6400 * h ^ 2 := calc
    _ ≤ 1600 * (w + 1) ^ 2 := ordinalReadWork_size_le w
    _ ≤ 1600 * (2 * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
    _ = _ := by ring
  have hRows : ordinalReadWork 0 n ≤ 6400 * h ^ 2 := calc
    _ ≤ 1600 * ((ordinalWidthWithWork n).value + 1) ^ 2 := ordinalReadWork_width_le n
    _ ≤ 1600 * (2 * h) ^ 2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (smallCursorWidth (hn.trans (hpow p 2 hp))) 2)
    _ = _ := by ring
  have hCount : n + 1 ≤ 2 * h ^ p := by
    rw [two_mul]
    exact Nat.add_le_add hn (Nat.pow_pos (seedSize_pos t))
  have hMatch : (w + 1) * (Q * h ^ 2 + ordinalReadWork 0 w + 4 * C) ≤
      2 * (Q + 6400 + 4 * D) * h ^ 3 := calc
    _ ≤ (2 * h) * (Q * h ^ 2 + 6400 * h ^ 2 + 4 * (D * h ^ 2)) :=
      Nat.mul_le_mul hw (Nat.add_le_add (Nat.add_le_add_left hCols _)
        (Nat.mul_le_mul_left _ (hNode.trans (Nat.mul_le_mul_left _ h12))))
    _ = _ := by ring
  calc
    _ ≤ (n + 1) * (240 * h ^ 2 + ((w + 1) * (Q * h ^ 2 + ordinalReadWork 0 w + 4 * C) + D * h) +
        ordinalReadWork 0 n + 2 * C) := Construction.lookup_work_le _ _ _ _ _ _ _ hx hq hv
    _ ≤ (2 * h ^ p) * (240 * h ^ 3 + (2 * (Q + 6400 + 4 * D) * h ^ 3 + D * h ^ 3) +
        6400 * h ^ 3 + 2 * (D * h ^ 3)) :=
      Nat.mul_le_mul hCount (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h23)
          (Nat.add_le_add hMatch (Nat.mul_le_mul_left _ (h12.trans h23))))
          (hRows.trans (Nat.mul_le_mul_left _ h23)))
        (Nat.mul_le_mul_left _ (hNode.trans (Nat.mul_le_mul_left _ (h12.trans h23)))))
    _ = _ := by rw [pow_add]; dsimp only [lookupFactor, D, Q]; ring

private theorem seedLookup_work_le {a : ℕ} (sizes : LookupSizes t) (hsize : k ≤ a * seedSize t)
    (entry : Ordinal t → Build k t)
    (he : ∀ x, (entry x).work ≤ nodeFactor a * seedSize t) :
    (seedLookup sizes entry).work ≤ lookupFactor a * seedSize t ^ 4 := by
  rw [sizes.eq_reference]
  let h := seedSize t
  have hc (x : Ordinal t) (j : Fin (seedWidth t)) :
      (compareSeed (k := k) false x j).work ≤ comparisonFactor a * h ^ 2 := calc
    _ ≤ (2 * nodeFactor a + 4) * h := compareSeed_work_le hsize false x j
    _ ≤ comparisonFactor a * h ^ 2 :=
      Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_self_pow (by decide) _)
  exact lookup_polynomial hsize (p := 1) (n := seedSize t) (by simp) (by decide)
    ((seedWidth_succ_le t).trans (Nat.le_mul_of_pos_left _ (by decide)))
    _ _ entry (fun _ => Nat.zero_le _) hc he

private abbrev actionProductFactor (a : ℕ) :=
  (a + 1) * (lookupFactor a + 3 * nodeFactor a + 1600 * (a + 1) ^ 2)

private theorem actionProduct_work_le {a : ℕ} (sizes : LookupSizes t) (hsize : k ≤ a * seedSize t)
    (inverse right : Bool) (i : Fin k) :
    (actionProduct sizes inverse right i).work ≤ actionProductFactor a * seedSize t ^ 5 := by
  let h := seedSize t
  let D := nodeFactor a
  have hNode : formulaNodeWork k t ≤ D * h := formulaNodeWork_le hsize
  have hCount : k + 1 ≤ (a + 1) * h := size_succ_le hsize
  have h12 : h ≤ h ^ 4 := Nat.le_self_pow (by decide) _
  have h24 : h ^ 2 ≤ h ^ 4 := Nat.pow_le_pow_right (seedSize_pos t) (by decide)
  have hScan : ordinalReadWork 0 k ≤ 1600 * (a + 1) ^ 2 * h ^ 2 := calc
    _ ≤ 1600 * (k + 1) ^ 2 := ordinalReadWork_size_le k
    _ ≤ 1600 * ((a + 1) * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCount 2)
    _ = _ := by ring
  have ha (j : Fin k) : (actionEntry sizes inverse i j).work ≤ lookupFactor a * h ^ 4 :=
    seedLookup_work_le sizes hsize (fun x => buildInput (.action inverse x i j)) (fun _ => hNode)
  calc
    _ ≤ (k + 1) * ((lookupFactor a * h ^ 4 + D * h) + ordinalReadWork 0 k + 2 * formulaNodeWork k t) :=
      Construction.dotFn_work_le _ _ _ (fun j => by
        simp only [Counted.bind_work, Counted.pure_work, buildInput, Nat.add_zero]
        exact Nat.add_le_add (ha j) hNode)
    _ ≤ ((a + 1) * h) * ((lookupFactor a * h ^ 4 + D * h ^ 4) +
        1600 * (a + 1) ^ 2 * h ^ 4 + 2 * (D * h ^ 4)) :=
      Nat.mul_le_mul hCount (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ h12) _)
        (hScan.trans (Nat.mul_le_mul_left _ h24)))
        (Nat.mul_le_mul_left _ (hNode.trans (Nat.mul_le_mul_left _ h12))))
    _ = _ := by dsimp only [actionProductFactor, D]; ring

private abbrev formulaBuildFactor (a : ℕ) := (actionProductFactor a + 2 * nodeFactor a) + lookupFactor a

private theorem multiplyBuild_work_le {a : ℕ} (sizes : LookupSizes t) (hsize : k ≤ a * seedSize t)
    (i : AddressBit k t) : (multiplyBuild sizes i).work ≤ formulaBuildFactor a * seedSize t ^ 5 := by
  let h := seedSize t
  have hNode : formulaNodeWork k t ≤ nodeFactor a * h := formulaNodeWork_le hsize
  cases i with
  | inl i =>
    have hN := hNode.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 5 ≠ 0) h))
    calc
      _ ≤ nodeFactor a * h ^ 5 + actionProductFactor a * h ^ 5 + nodeFactor a * h ^ 5 :=
        Nat.add_le_add (Nat.add_le_add hN (actionProduct_work_le sizes hsize false true i)) hN
      _ = (actionProductFactor a + 2 * nodeFactor a) * h ^ 5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  | inr j =>
    rw [sizes.eq_reference]
    have hSplit (i : Fin (h * h)) : (splitMeasuredWithWork i).work ≤ 240 * h ^ 2 := calc
      _ ≤ 60 * ((ordinalWidthWithWork (h * h)).value + 1) ^ 2 := splitMeasuredWithWork_work_le_width i
      _ ≤ 60 * (2 * h) ^ 2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (smallCursorWidth (by rw [pow_two] : h * h ≤ seedSize t ^ 2)) 2)
      _ = _ := by ring
    have hw : seedWidth t + seedWidth t + 1 ≤ 2 * h := by
      have hs := seedWidth_succ_le t
      omega
    have hp : (multiplyBuild (LookupSizes.reference t) (.inr j : AddressBit k t)).work ≤ lookupFactor a * h ^ 5 :=
      lookup_polynomial hsize (p := 2) (by rw [pow_two]) (by decide) hw
        (fun i : Fin (h * h) => splitMeasuredWithWork i) comparePair
        (fun p => buildInput (.product p.1 p.2 j)) hSplit (comparePair_work_le hsize) (fun _ => hNode)
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

private theorem invertBuild_work_le {a : ℕ} (sizes : LookupSizes t) (hsize : k ≤ a * seedSize t)
    (i : AddressBit k t) : (invertBuild sizes i).work ≤ formulaBuildFactor a * seedSize t ^ 5 := by
  cases i with
  | inl i =>
    exact (actionProduct_work_le sizes hsize true false i).trans
      (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  | inr j =>
    have hp : (invertBuild sizes (.inr j : AddressBit k t)).work ≤ lookupFactor a * seedSize t ^ 4 :=
      seedLookup_work_le sizes hsize (fun x => buildInput (.inverse x j)) (fun _ => formulaNodeWork_le hsize)
    exact hp.trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (seedSize_pos t) (by decide)))

private theorem storeFormulas_work_le {a : ℕ} (hsize : k ≤ a * seedSize t) (build : AddressBit k t → Build k t)
    (hb : ∀ i, (build i).work ≤ formulaBuildFactor a * seedSize t ^ 5) :
    (storeFormulas build).work ≤ 2 * ((a + 1) * (formulaBuildFactor a + 2000 * (a + 1) ^ 2)) *
      seedSize t ^ 6 := by
  let h := seedSize t
  let K := formulaBuildFactor a
  let B := 2000 * (a + 1) ^ 2
  have hCount : k + 1 ≤ (a + 1) * h := size_succ_le hsize
  have hw : seedWidth t + 1 ≤ (a + 1) * h :=
    (seedWidth_succ_le t).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have storeBound {n : ℕ} (hn : n + 1 ≤ (a + 1) * h) (f : Fin n → Build k t)
      (hf : ∀ i, (f i).work ≤ K * h ^ 5) :
      (Counted.vectorOfFnWithWork f).work ≤ ((a + 1) * (K + B)) * h ^ 6 := by
    have hControl : Counted.tableControlWork n ≤ B * h ^ 5 := calc
      _ ≤ 2000 * ((a + 1) * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
      _ = B * h ^ 2 := by dsimp only [B]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (seedSize_pos t) (by decide))
    calc
      _ ≤ (n + 1) * (K * h ^ 5 + Counted.tableControlWork n) := Counted.vectorOfFnWithWork_work_le f _ hf
      _ ≤ ((a + 1) * h) * (K * h ^ 5 + B * h ^ 5) :=
        Nat.mul_le_mul hn (Nat.add_le_add_left hControl _)
      _ = _ := by ring
  calc
    _ ≤ ((a + 1) * (K + B)) * h ^ 6 + ((a + 1) * (K + B)) * h ^ 6 := by
      simp only [storeFormulas, Counted.bind_work, Counted.pure_work, Nat.add_zero]
      exact Nat.add_le_add (storeBound hCount _ (fun i => hb (.inl i)))
        (storeBound hw _ (fun i => hb (.inr i)))
    _ = _ := by ring

private theorem lookupSizesWithWork_polynomial (t : ℕ) :
    (lookupSizesWithWork t).work ≤ 2544 * seedSize t ^ 3 := by
  let h := seedSize t
  let order := extensionCardinalityWithWork 0 t
  have hp := seedSize_pos t
  have ho : order.value = h := by simp only [order, h, extensionCardinalityWithWork_value, Nat.zero_add, seedSize, seedWidth]
  have hOrder : order.work ≤ 2056 * h ^ 3 := by
    simpa only [order, h, seedSize, seedWidth, Nat.zero_add, one_pow, Nat.mul_one] using
      (extensionCardinalityWithWork_work_le (a := 0) (k := 0) (t := t) (Nat.zero_le _))
  have hFit : order.value < 2 ^ h := ho.trans_lt Nat.lt_two_pow_self
  have hPair : (multiplyNatWithWork order.value order.value).work ≤ 480 * h ^ 3 := calc
    _ ≤ 120 * (h + 1) ^ 2 := multiplyNatWithWork_work_le_of_fits hFit hFit
    _ ≤ 120 * (2 * h) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 480 * h ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  change order.work + (multiplyNatWithWork order.value order.value).work + 8 ≤ _
  calc
    _ ≤ 2056 * h ^ 3 + 480 * h ^ 3 + 8 * h ^ 3 :=
      Nat.add_le_add (Nat.add_le_add hOrder hPair) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by ring

def formulaPreparationConstant (a : ℕ) :=
  2544 + 4 * ((a + 1) * (formulaBuildFactor a + 2000 * (a + 1) ^ 2))

/-- Bound the work to enumerate, construct and store the address formulas. -/
theorem prepareAddressFormulasWithWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    (prepareAddressFormulasWithWork k t).work ≤ formulaPreparationConstant a * (2 ^ (8 * t)) ^ 6 := by
  let C := (a + 1) * (formulaBuildFactor a + 2000 * (a + 1) ^ 2)
  let h := seedSize t
  let sizes := lookupSizesWithWork t
  have hSetup : sizes.work ≤ 2544 * h ^ 6 :=
    (lookupSizesWithWork_polynomial t).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (seedSize_pos t) (by decide)))
  calc
    _ ≤ 2544 * h ^ 6 + ((2 * C) * h ^ 6 + (2 * C) * h ^ 6) :=
      Nat.add_le_add hSetup (Nat.add_le_add
        (storeFormulas_work_le hsize (multiplyBuild sizes.value) (multiplyBuild_work_le sizes.value hsize))
        (storeFormulas_work_le hsize (invertBuild sizes.value) (invertBuild_work_le sizes.value hsize)))
    _ = _ := by dsimp only [formulaPreparationConstant, C]; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic
