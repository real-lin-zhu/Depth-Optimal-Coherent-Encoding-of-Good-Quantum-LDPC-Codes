import QLDPCEncoding.CongruencePackedArithmetic

/-!
# Sequential operand and table reads

Copy the operand words and each table row in order using measured cursors.
Load a port by a packed decrement scan at each level of the resulting lists.
-/

namespace QLDPCEncoding.IndexedEntries

def readFiniteListUsingSizeWithWork {A : Type*} {n : ℕ} (size : ℕ) (hsize : size = n)
    (xs : List A) (i : Fin n) : Counted (Option A) :=
  readFiniteListWithWork xs (i.cast hsize.symm)

theorem readFiniteListUsingSizeWithWork_eq {A : Type*} {n : ℕ} (size : ℕ) (hsize : size = n)
    (xs : List A) (i : Fin n) :
    readFiniteListUsingSizeWithWork size hsize xs i = readFiniteListWithWork xs i := by
  subst size
  rfl

end QLDPCEncoding.IndexedEntries

namespace QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic

open BinaryKernelElimination BinaryWordWork

variable {k t : ℕ}

private def copyVectorCell {A B : Type} {n : ℕ} (cost : ℕ) (xs : Vector A n)
    (copy : A → Counted B) (i : Fin n) : Counted B :=
  let result := copy xs[i.val]
  ⟨result.value, result.work + cost⟩

private def copyVectorWithWork {A B : Type} (size : ℕ) (xs : Vector A size) (copy : A → Counted B) :
    Counted (List B) :=
  let width := ordinalWidthWithWork size
  let entries := Counted.listOfFnWithWork (copyVectorCell (8 * (width.value + 1)) xs copy)
  ⟨entries.value, width.work + entries.work⟩

private theorem copyVectorWithWork_value {A B : Type} (size : ℕ) (xs : Vector A size) (copy : A → Counted B) :
    (copyVectorWithWork size xs copy).value = xs.toList.map (fun x => (copy x).value) := by
  simp only [copyVectorWithWork, Counted.listOfFnWithWork_value, copyVectorCell]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]

private def copyWordListWithWork (size : ℕ) (xs : Word size) : Counted (List Bit) :=
  copyVectorWithWork size xs pure

private theorem copyWordListWithWork_value (size : ℕ) (xs : Word size) :
    (copyWordListWithWork size xs).value = xs.toList := by
  simp only [copyWordListWithWork, copyVectorWithWork_value, Counted.pure_value]
  exact List.map_id _

private def copyRowsWithWork (rows width : ℕ) (xs : Vector (Word width) rows) : Counted (List (List Bit)) :=
  copyVectorWithWork rows xs (copyWordListWithWork width)

private theorem copyRowsWithWork_value (rows width : ℕ) (xs : Vector (Word width) rows) :
    (copyRowsWithWork rows width xs).value = xs.toList.map Vector.toList := by
  simp only [copyRowsWithWork, copyVectorWithWork_value, copyWordListWithWork_value]

private def copyTableWithWork (slices rows width : ℕ) (xs : Vector (Vector (Word width) rows) slices) :
    Counted (List (List (List Bit))) :=
  copyVectorWithWork slices xs (copyRowsWithWork rows width)

private theorem copyTableWithWork_value (slices rows width : ℕ) (xs : Vector (Vector (Word width) rows) slices) :
    (copyTableWithWork slices rows width xs).value = xs.toList.map (fun r => r.toList.map Vector.toList) := by
  simp only [copyTableWithWork, copyVectorWithWork_value, copyRowsWithWork_value]

private def copySeedListWithWork (width : ℕ) (hw : width = 8 * t) (x : Ordinal t) : Counted (List Bit) :=
  Counted.listOfFnUsingSizeWithWork width hw fun i => ⟨ordinalBits x i, 4 * (width + 1)⟩

private theorem copySeedListWithWork_value (width : ℕ) (hw : width = 8 * t) (x : Ordinal t) :
    (copySeedListWithWork width hw x).value = List.ofFn (ordinalBits x) := by
  simp only [copySeedListWithWork, Counted.listOfFnUsingSizeWithWork_eq, Counted.listOfFnWithWork_value]

private structure InputMemory where
  dual : Bool → List Bit
  seed : Bool → List Bit
  products : List (List (List Bit))
  inverses : List (List Bit)
  actions : Bool → List (List (List Bit))

private def inputMemory (tables : Tables k t) (x y : ExtensionAddress k t) : InputMemory where
  dual b := if b then y.1.toList else x.1.toList
  seed b := if b then List.ofFn (ordinalBits y.2) else List.ofFn (ordinalBits x.2)
  products := tables.products.toList.map (fun r => r.toList.map Vector.toList)
  inverses := tables.inverses.toList.map Vector.toList
  actions b :=
    if b then tables.inverseActions.toList.map (fun r => r.toList.map Vector.toList)
    else tables.actions.toList.map (fun r => r.toList.map Vector.toList)

private def copyInputsWithWork (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) : Counted InputMemory :=
  let xDual := copyWordListWithWork k x.1
  let yDual := copyWordListWithWork k y.1
  let xSeed := copySeedListWithWork width hw x.2
  let ySeed := copySeedListWithWork width hw y.2
  let products := copyTableWithWork order order width (cast (by rw [hw, ho]) tables.products)
  let inverses := copyRowsWithWork order width (cast (by rw [hw, ho]) tables.inverses)
  let actions := copyTableWithWork order k k (cast (congrArg (Vector (Vector (Word k) k)) ho.symm) tables.actions)
  let inverseActions :=
    copyTableWithWork order k k (cast (congrArg (Vector (Vector (Word k) k)) ho.symm) tables.inverseActions)
  ⟨⟨(fun b => if b then yDual.value else xDual.value), (fun b => if b then ySeed.value else xSeed.value),
    products.value, inverses.value, fun b => if b then inverseActions.value else actions.value⟩,
    xDual.work + yDual.work + xSeed.work + ySeed.work + products.work + inverses.work + actions.work +
      inverseActions.work + 16⟩

private theorem copyInputsWithWork_value (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) :
    (copyInputsWithWork width order hw ho tables x y).value = inputMemory tables x y := by
  subst width
  subst order
  simp only [copyInputsWithWork, inputMemory, cast_eq, copyWordListWithWork_value, copySeedListWithWork_value,
    copyRowsWithWork_value, copyTableWithWork_value]

private def readSlotWithWork {A : Type*} {n : ℕ} (size : ℕ) (hsize : size = n)
    (xs : List A) (i : Fin n) (fallback : A) : Counted A :=
  let read := IndexedEntries.readFiniteListUsingSizeWithWork size hsize xs i
  ⟨read.value.getD fallback, read.work + 2⟩

private theorem readSlotWithWork_value {A : Type*} {n : ℕ} (size : ℕ) (hsize : size = n)
    (xs : List A) (i : Fin n) (fallback : A) :
    (readSlotWithWork size hsize xs i fallback).value = xs.getD i.val fallback := by
  simp only [readSlotWithWork, IndexedEntries.readFiniteListUsingSizeWithWork_eq,
    IndexedEntries.readFiniteListWithWork_value, List.getD_eq_getElem?_getD]

private theorem readSlot_map_value {A B : Type*} {n : ℕ} (size : ℕ) (hsize : size = n)
    (xs : Vector A n) (f : A → B) (i : Fin n) (fallback : B) :
    (readSlotWithWork size hsize (xs.toList.map f) i fallback).value = f xs[i.val] := by
  have hi : i.val < (xs.toList.map f).length := by simpa only [List.length_map, Vector.length_toList] using i.isLt
  rw [readSlotWithWork_value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some, List.getElem_map, Vector.getElem_toList]

private theorem readSlot_word_value {n : ℕ} (size : ℕ) (hsize : size = n) (xs : Word n) (i : Fin n) :
    (readSlotWithWork size hsize xs.toList i 0).value = word xs i := by
  simpa only [List.map_id_fun, id_eq, word] using readSlot_map_value size hsize xs id i 0

private theorem readSlot_seed_value (width : ℕ) (hw : width = 8 * t) (x : Ordinal t) (i : Fin (8 * t)) :
    (readSlotWithWork width hw (List.ofFn (ordinalBits x)) i 0).value = ordinalBits x i := by
  have hi : i.val < (List.ofFn (ordinalBits x)).length := by simpa only [List.length_ofFn] using i.isLt
  rw [readSlotWithWork_value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some, List.getElem_ofFn]

private def readPortWithWork (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (memory : InputMemory) : Input k t → Counted Bit
  | .dual b i => readSlotWithWork k rfl (memory.dual b) i 0
  | .seed b j => readSlotWithWork width hw (memory.seed b) j 0
  | .product x y j => do
    let rows ← readSlotWithWork order ho memory.products x []
    let row ← readSlotWithWork order ho rows y []
    readSlotWithWork width hw row j 0
  | .inverse x j => do
    let row ← readSlotWithWork order ho memory.inverses x []
    readSlotWithWork width hw row j 0
  | .action inverse x i j => do
    let rows ← readSlotWithWork order ho (memory.actions inverse) x []
    let row ← readSlotWithWork k rfl rows i []
    readSlotWithWork k rfl row j 0

private theorem readPortWithWork_value (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) (p : Input k t) :
    (readPortWithWork width order hw ho (inputMemory tables x y) p).value = inputs tables x y p := by
  cases p with
  | dual b i => cases b <;> simp only [readPortWithWork, inputMemory, Bool.false_eq_true, if_false, if_true,
      readSlot_word_value, inputs]
  | seed b j => cases b <;> simp only [readPortWithWork, inputMemory, Bool.false_eq_true, if_false, if_true,
      readSlot_seed_value, inputs]
  | product u v j => simp only [readPortWithWork, inputMemory, Counted.bind_value, readSlot_map_value,
      readSlot_word_value, inputs]
  | inverse u j => simp only [readPortWithWork, inputMemory, Counted.bind_value, readSlot_map_value,
      readSlot_word_value, inputs]
  | action b u i j => cases b <;> simp only [readPortWithWork, inputMemory, Counted.bind_value, Bool.false_eq_true,
      if_false, if_true, readSlot_map_value, readSlot_word_value, inputs]

def prepareInputReaderWithWork (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) : Counted (Input k t → Counted Bit) :=
  readPortWithWork width order hw ho <$> copyInputsWithWork width order hw ho tables x y

theorem prepareInputReaderWithWork_value (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) (p : Input k t) :
    ((prepareInputReaderWithWork width order hw ho tables x y).value p).value = inputs tables x y p := by
  simp only [prepareInputReaderWithWork, Counted.map_value, copyInputsWithWork_value, readPortWithWork_value]

private abbrev inputDimension (k t : ℕ) : ℕ := k + 2 ^ (8 * t) + 8 * t + 1
private abbrev copyStep (d c : ℕ) : ℕ := d * (c + 2040 * d ^ 2)
private abbrev slotReadWork (d : ℕ) : ℕ := 50 * d ^ 2 + 2

def inputReaderPreparationWork (k t : ℕ) : ℕ :=
  let d := inputDimension k t
  8 * copyStep d (copyStep d (copyStep d 0)) + 16

def inputReaderPortWork (k t : ℕ) : ℕ := 3 * slotReadWork (inputDimension k t)

private theorem dualDimension_le (k t : ℕ) : k + 1 ≤ inputDimension k t :=
  Nat.add_le_add_right ((Nat.le_add_right k (2 ^ (8 * t))).trans (Nat.le_add_right _ (8 * t))) 1

private theorem seedWidth_le (k t : ℕ) : 8 * t + 1 ≤ inputDimension k t :=
  Nat.add_le_add_right (Nat.le_add_left (8 * t) (k + 2 ^ (8 * t))) 1

private theorem seedOrder_le (k t : ℕ) : 2 ^ (8 * t) + 1 ≤ inputDimension k t :=
  Nat.add_le_add_right ((Nat.le_add_left (2 ^ (8 * t)) k).trans (Nat.le_add_right _ (8 * t))) 1

private theorem copyVectorWithWork_work_le {A B : Type} {d : ℕ} (n : ℕ)
    (xs : Vector A n) (copy : A → Counted B) (C : ℕ) (hd : n + 1 ≤ d) (hc : ∀ x, (copy x).work ≤ C) :
    (copyVectorWithWork n xs copy).work ≤ copyStep d C := by
  let width := ordinalWidthWithWork n
  have hw : width.value + 1 ≤ d := by
    have hbits : width.value ≤ n := by
      rw [ordinalWidthWithWork_value]
      exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    exact (Nat.add_le_add_right hbits 1).trans hd
  have hp : 0 < d := (Nat.succ_pos n).trans_le hd
  have hWork : width.work ≤ 16 * d ^ 2 := (ordinalWidthWithWork_work_le n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2))
  have hCopy (i : Fin n) : (copyVectorCell (8 * (width.value + 1)) xs copy i).work ≤ C + 8 * d ^ 2 :=
    Nat.add_le_add (hc _) (Nat.mul_le_mul_left _ (hw.trans (Nat.le_self_pow (by decide) _)))
  have hCursor : Counted.tableControlWork n ≤ 2000 * d ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
  change width.work + (Counted.listOfFnWithWork (copyVectorCell (8 * (width.value + 1)) xs copy)).work ≤ _
  calc
    _ ≤ 16 * d ^ 2 + (n + 1) * (C + 8 * d ^ 2 + Counted.tableControlWork n) :=
      Nat.add_le_add hWork (Counted.listOfFnWithWork_work_le _ _ hCopy)
    _ ≤ d * (16 * d ^ 2) + d * (C + 8 * d ^ 2 + 2000 * d ^ 2) :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ hp)
        (Nat.mul_le_mul hd (Nat.add_le_add_left hCursor _))
    _ = d * (C + 2024 * d ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)

private theorem copySeedListWithWork_work_le (width : ℕ) (hw : width = 8 * t) (x : Ordinal t) {d : ℕ}
    (hd : 8 * t + 1 ≤ d) : (copySeedListWithWork width hw x).work ≤ copyStep d 0 := by
  subst width
  have hBit : 4 * (8 * t + 1) ≤ 4 * d ^ 2 :=
    Nat.mul_le_mul_left _ (hd.trans (Nat.le_self_pow (by decide) _))
  have hCursor : Counted.tableControlWork (8 * t) ≤ 2000 * d ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
  simp only [copySeedListWithWork, Counted.listOfFnUsingSizeWithWork_eq]
  calc
    _ ≤ (8 * t + 1) * (4 * (8 * t + 1) + Counted.tableControlWork (8 * t)) :=
      Counted.listOfFnWithWork_work_le _ _ (fun _ => Nat.le_refl _)
    _ ≤ d * (4 * d ^ 2 + 2000 * d ^ 2) := Nat.mul_le_mul hd (Nat.add_le_add hBit hCursor)
    _ = d * (2004 * d ^ 2) := by ring
    _ ≤ d * (2040 * d ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 2004 ≤ 2040))
    _ = _ := by simp only [copyStep, Nat.zero_add]

theorem prepareInputReaderWithWork_work_le (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) :
    (prepareInputReaderWithWork width order hw ho tables x y).work ≤ inputReaderPreparationWork k t := by
  subst width
  subst order
  let width := 8 * t
  let order := 2 ^ (8 * t)
  let d := inputDimension k t
  let C₁ := copyStep d 0
  let C₂ := copyStep d C₁
  let C₃ := copyStep d C₂
  have hpos : 0 < d := (Nat.succ_pos k).trans_le (dualDimension_le k t)
  have hStep (C : ℕ) : C ≤ copyStep d C :=
    (Nat.le_mul_of_pos_left _ hpos).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have hLow : C₁ ≤ C₃ := (hStep C₁).trans (hStep C₂)
  have hWord (size : ℕ) (xs : Word size) (hn : size + 1 ≤ d) :
      (copyWordListWithWork size xs).work ≤ C₁ :=
    copyVectorWithWork_work_le size xs pure 0 hn (fun _ => Nat.le_refl _)
  have hRows (rows bits : ℕ) (xs : Vector (Word bits) rows) (hm : rows + 1 ≤ d) (hn : bits + 1 ≤ d) :
      (copyRowsWithWork rows bits xs).work ≤ C₂ :=
    copyVectorWithWork_work_le rows xs _ C₁ hm (fun word => hWord bits word hn)
  have hTable (slices rows bits : ℕ) (xs : Vector (Vector (Word bits) rows) slices)
      (hl : slices + 1 ≤ d) (hm : rows + 1 ≤ d) (hn : bits + 1 ≤ d) :
      (copyTableWithWork slices rows bits xs).work ≤ C₃ :=
    copyVectorWithWork_work_le slices xs _ C₂ hl (fun matrix => hRows rows bits matrix hm hn)
  have hk := dualDimension_le k t
  have hs := seedWidth_le k t
  have ho' := seedOrder_le k t
  have hxDual := (hWord k x.1 hk).trans hLow
  have hyDual := (hWord k y.1 hk).trans hLow
  have hxSeed := (copySeedListWithWork_work_le width rfl x.2 hs).trans hLow
  have hySeed := (copySeedListWithWork_work_le width rfl y.2 hs).trans hLow
  have hProduct := hTable order order width tables.products ho' ho' hs
  have hInverse := (hRows order width tables.inverses ho' hs).trans (hStep C₂)
  have hAction := hTable order k k tables.actions ho' hk hk
  have hInverseAction := hTable order k k tables.inverseActions ho' hk hk
  dsimp only [width, order] at hxSeed hySeed hProduct hInverse hAction hInverseAction
  simp only [prepareInputReaderWithWork, Counted.map_work, copyInputsWithWork, cast_eq]
  change _ ≤ 8 * C₃ + 16
  omega

private theorem readSlot_work_le {A : Type*} {n d : ℕ} (size : ℕ) (hsize : size = n)
    (xs : List A) (i : Fin n) (fallback : A) (hlen : xs.length = n) (hd : n + 1 ≤ d) :
    (readSlotWithWork size hsize xs i fallback).work ≤ slotReadWork d := by
  simp only [readSlotWithWork, IndexedEntries.readFiniteListUsingSizeWithWork_eq]
  exact Nat.add_le_add_right ((IndexedEntries.readFiniteListWithWork_work_le xs i hlen).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))) _

private theorem readPortWithWork_work_le (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) (port : Input k t) :
    (readPortWithWork width order hw ho (inputMemory tables x y) port).work ≤ inputReaderPortWork k t := by
  let d := inputDimension k t
  let C := slotReadWork d
  have hMap {A B : Type} {n : ℕ} (size : ℕ) (hs : size = n)
      (xs : Vector A n) (f : A → B) (i : Fin n) (fallback : B) (hn : n + 1 ≤ d) :
      (readSlotWithWork size hs (xs.toList.map f) i fallback).work ≤ C :=
    readSlot_work_le size hs _ i fallback (by simp only [List.length_map, Vector.length_toList]) hn
  have hWord {n : ℕ} (size : ℕ) (hs : size = n) (xs : Word n) (i : Fin n) (hn : n + 1 ≤ d) :
      (readSlotWithWork size hs xs.toList i 0).work ≤ C :=
    readSlot_work_le size hs _ i 0 Vector.length_toList hn
  have hSeed (z : Ordinal t) (j : Fin (8 * t)) :
      (readSlotWithWork width hw (List.ofFn (ordinalBits z)) j 0).work ≤ C :=
    readSlot_work_le width hw _ j 0 List.length_ofFn (seedWidth_le k t)
  have hk := dualDimension_le k t
  have hs := seedWidth_le k t
  have ho' := seedOrder_le k t
  have hOne : C ≤ 3 * C := Nat.le_mul_of_pos_left _ (by decide)
  have hTwo : C + C ≤ 3 * C := (two_mul C).symm.le.trans (Nat.mul_le_mul_right _ (by decide))
  have hThree : C + (C + C) ≤ 3 * C := by omega
  change _ ≤ 3 * C
  cases port with
  | dual b i =>
    cases b
    · exact (hWord k rfl x.1 i hk).trans hOne
    · exact (hWord k rfl y.1 i hk).trans hOne
  | seed b j =>
    cases b
    · exact (hSeed x.2 j).trans hOne
    · exact (hSeed y.2 j).trans hOne
  | product u v j =>
    simp only [readPortWithWork, inputMemory, Counted.bind_work, readSlot_map_value]
    exact (Nat.add_le_add (hMap order ho tables.products
      (fun rows : Vector (Word (8 * t)) (2 ^ (8 * t)) => rows.toList.map Vector.toList) u [] ho')
      (Nat.add_le_add (hMap order ho tables.products[u.val] (fun row : Word (8 * t) => row.toList) v [] ho')
        (hWord width hw tables.products[u.val][v.val] j hs))).trans hThree
  | inverse u j =>
    simp only [readPortWithWork, inputMemory, Counted.bind_work, readSlot_map_value]
    exact (Nat.add_le_add (hMap order ho tables.inverses (fun row : Word (8 * t) => row.toList) u [] ho')
      (hWord width hw tables.inverses[u.val] j hs)).trans hTwo
  | action b u i j =>
    have hAction (tab : Vector (Vector (Word k) k) (2 ^ (8 * t))) :
        ((readSlotWithWork order ho (tab.toList.map (fun row => row.toList.map Vector.toList)) u []).work +
          ((readSlotWithWork k rfl (tab[u.val].toList.map Vector.toList) i []).work +
            (readSlotWithWork k rfl tab[u.val][i.val].toList j 0).work)) ≤ 3 * C :=
      (Nat.add_le_add (hMap order ho tab (fun rows : Vector (Word k) k => rows.toList.map Vector.toList) u [] ho')
        (Nat.add_le_add (hMap k rfl tab[u.val] (fun row : Word k => row.toList) i [] hk)
          (hWord k rfl tab[u.val][i.val] j hk))).trans hThree
    cases b
    · simpa only [readPortWithWork, inputMemory, Counted.bind_work, Bool.false_eq_true, if_false, readSlot_map_value]
        using hAction tables.actions
    · simpa only [readPortWithWork, inputMemory, Counted.bind_work, if_true, readSlot_map_value]
        using hAction tables.inverseActions

theorem prepareInputReaderWithWork_port_work_le (width order : ℕ) (hw : width = 8 * t) (ho : order = 2 ^ (8 * t))
    (tables : Tables k t) (x y : ExtensionAddress k t) (p : Input k t) :
    ((prepareInputReaderWithWork width order hw ho tables x y).value p).work ≤ inputReaderPortWork k t := by
  simp only [prepareInputReaderWithWork, Counted.map_value, copyInputsWithWork_value]
  exact readPortWithWork_work_le width order hw ho tables x y p

private theorem inputDimension_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    inputDimension k t ≤ (a + 2) * 2 ^ (8 * t) := by
  let h := 2 ^ (8 * t)
  have hs : 8 * t + 1 ≤ h := Nat.lt_two_pow_self
  change k + h + 8 * t + 1 ≤ _
  rw [Nat.add_assoc (k + h) (8 * t) 1]
  calc
    _ ≤ a * h + h + h := Nat.add_le_add (Nat.add_le_add_right hsize _) hs
    _ = _ := by change _ = (a + 2) * h; ring

private theorem copyStep_polynomial {d A h p K C : ℕ} (hd : d ≤ A * h) (hp : 0 < h)
    (hPower : 2 ≤ p) (hWork : K ≤ C * h ^ p) :
    copyStep d K ≤ copyStep A C * h ^ (p + 1) := by
  have hSquare : d ^ 2 ≤ A ^ 2 * h ^ p := calc
    _ ≤ (A * h) ^ 2 := Nat.pow_le_pow_left hd 2
    _ = A ^ 2 * h ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hPower)
  calc
    _ ≤ (A * h) * (C * h ^ p + 2040 * (A ^ 2 * h ^ p)) :=
      Nat.mul_le_mul hd (Nat.add_le_add hWork (Nat.mul_le_mul_left _ hSquare))
    _ = _ := by rw [pow_succ]; dsimp only [copyStep]; ring

def inputReaderPreparationConstant (a : ℕ) : ℕ :=
  8 * copyStep (a + 2) (copyStep (a + 2) (copyStep (a + 2) 0)) + 16

theorem inputReaderPreparationWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    inputReaderPreparationWork k t ≤ inputReaderPreparationConstant a * (2 ^ (8 * t)) ^ 5 := by
  let h := 2 ^ (8 * t)
  let d := inputDimension k t
  let A := a + 2
  have hd : d ≤ A * h := inputDimension_polynomial hsize
  have hp : 0 < h := Nat.pow_pos (by decide)
  have h₁ : copyStep d 0 ≤ copyStep A 0 * h ^ 3 :=
    copyStep_polynomial hd hp (by decide : 2 ≤ 2) (by simp)
  have h₂ : copyStep d (copyStep d 0) ≤ copyStep A (copyStep A 0) * h ^ 4 :=
    copyStep_polynomial hd hp (by decide : 2 ≤ 3) h₁
  let C₃ := copyStep A (copyStep A (copyStep A 0))
  have h₃ : copyStep d (copyStep d (copyStep d 0)) ≤ C₃ * h ^ 5 :=
    copyStep_polynomial hd hp (by decide : 2 ≤ 4) h₂
  calc
    _ ≤ 8 * (C₃ * h ^ 5) + 16 * h ^ 5 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₃) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    _ = _ := by change _ = (8 * C₃ + 16) * h ^ 5; ring

def inputReaderPortConstant (a : ℕ) : ℕ := 3 * slotReadWork (a + 2)

theorem inputReaderPortWork_polynomial {a : ℕ} (hsize : k ≤ a * 2 ^ (8 * t)) :
    inputReaderPortWork k t ≤ inputReaderPortConstant a * (2 ^ (8 * t)) ^ 2 := by
  let h := 2 ^ (8 * t)
  let d := inputDimension k t
  let A := a + 2
  have hSquare : d ^ 2 ≤ A ^ 2 * h ^ 2 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (inputDimension_polynomial hsize) _
  calc
    _ ≤ 3 * (50 * (A ^ 2 * h ^ 2) + 2 * h ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hSquare)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))))
    _ = _ := by dsimp only [inputReaderPortConstant, slotReadWork, A, h]; ring

end QLDPCEncoding.CongruenceSeed.SLThreeAddress.PackedArithmetic
