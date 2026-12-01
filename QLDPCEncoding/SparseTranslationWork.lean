import QLDPCEncoding.Counted
import QLDPCEncoding.NativeOrderedTerms

/-!
# Work of assembling sparse translation lists

Read the ordered generator table, retain the last occurrence of each
address, and add the coefficients for that address in the binary field.
The lookup and comparison routines supply the address-level charges.
-/

namespace QLDPCEncoding.OrderedTranslationTerms

variable {A I J X : Type}

private def memberWithWork (equal : X → X → Counted Bool) (x : X) : List X → Counted Bool
  | [] => ⟨false, 1⟩
  | y :: ys =>
    let test := equal x y
    let rest := if test.value then pure true else memberWithWork equal x ys
    ⟨rest.value, test.work + rest.work + 2⟩

private theorem memberWithWork_value [DecidableEq X] (equal : X → X → Counted Bool)
    (he : ∀ x y, (equal x y).value = decide (x = y)) (x : X) (xs : List X) :
    (memberWithWork equal x xs).value = decide (x ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y <;> simp [memberWithWork, he, h, ih]

private theorem memberWithWork_work_le (equal : X → X → Counted Bool) (x : X) (xs : List X)
    (K : ℕ) (he : ∀ y z, (equal y z).work ≤ K) :
    (memberWithWork equal x xs).work ≤ xs.length * (K + 2) + 1 := by
  induction xs with
  | nil => simp [memberWithWork]
  | cons y ys ih =>
    have h := he x y
    simp only [memberWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · simp only [Counted.pure_work]
      omega
    · omega

private def distinctWithWork (equal : X → X → Counted Bool) : List X → Counted (List X)
  | [] => ⟨[], 1⟩
  | x :: xs =>
    let repeated := memberWithWork equal x xs
    let rest := distinctWithWork equal xs
    ⟨if repeated.value then rest.value else x :: rest.value, repeated.work + rest.work + 2⟩

private theorem distinctWithWork_value [DecidableEq X] (equal : X → X → Counted Bool)
    (he : ∀ x y, (equal x y).value = decide (x = y)) (xs : List X) :
    (distinctWithWork equal xs).value = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [distinctWithWork, memberWithWork_value equal he, decide_eq_true_eq, ih, List.dedup_cons]

private theorem distinctWithWork_work_le (equal : X → X → Counted Bool) (xs : List X)
    (K : ℕ) (he : ∀ x y, (equal x y).work ≤ K) :
    (distinctWithWork equal xs).work ≤ xs.length ^ 2 * (K + 5) + 1 := by
  induction xs with
  | nil => simp [distinctWithWork]
  | cons x xs ih =>
    let n := xs.length
    change (distinctWithWork equal xs).work ≤ n ^ 2 * (K + 5) + 1 at ih
    have test : (memberWithWork equal x xs).work + 2 ≤ (n + 1) * (K + 5) := calc
      _ ≤ n * (K + 2) + 1 + 2 := Nat.add_le_add_right (memberWithWork_work_le equal x xs K he) _
      _ = n * (K + 2) + 3 := by omega
      _ ≤ n * (K + 5) + (K + 5) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    have hsize : n ^ 2 + (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
    change (memberWithWork equal x xs).work + (distinctWithWork equal xs).work + 2 ≤
      (n + 1) ^ 2 * (K + 5) + 1
    calc
      _ ≤ n ^ 2 * (K + 5) + 1 + (n + 1) * (K + 5) := by omega
      _ = (n ^ 2 + (n + 1)) * (K + 5) + 1 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hsize) _

private def coefficientWithWork (equal : X → X → Counted Bool) (weight : A → Counted Bit) (g : X) :
    List (A × X) → Counted Bit
  | [] => ⟨0, 1⟩
  | (a, shift) :: rest =>
    let test := equal shift g
    let term := if test.value then weight a else pure 0
    let tail := coefficientWithWork equal weight g rest
    ⟨term.value + tail.value, test.work + term.work + tail.work + 4⟩

private theorem coefficientWithWork_value [DecidableEq X] (equal : X → X → Counted Bool)
    (he : ∀ x y, (equal x y).value = decide (x = y)) (weight : A → Counted Bit) (g : X)
    (entries : List (A × X)) :
    (coefficientWithWork equal weight g entries).value =
      (entries.map (fun p => if p.2 = g then (weight p.1).value else 0)).sum := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, shift⟩ := p
    by_cases h : shift = g <;> simp [coefficientWithWork, he, h, ih]

private theorem coefficientWithWork_work_le (equal : X → X → Counted Bool)
    (weight : A → Counted Bit) (g : X) (entries : List (A × X)) (K : ℕ)
    (he : ∀ x y, (equal x y).work ≤ K) (hw : ∀ a, (weight a).work ≤ K) :
    (coefficientWithWork equal weight g entries).work ≤ entries.length * (2 * K + 4) + 1 := by
  induction entries with
  | nil => simp [coefficientWithWork]
  | cons p rest ih =>
    obtain ⟨a, shift⟩ := p
    have h := he shift g
    have h' := hw a
    simp only [coefficientWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · omega
    · simp only [Counted.pure_work]
      omega

/-- Count the sparse scan, charging `lookupWork` for each generator lookup. -/
def termsWithWork (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Counted Bit) : Counted (List (TranslationTerm I J X)) :=
  let entries := Counted.scan labels (fun a => ⟨(a, generator a), lookupWork + 6⟩)
  let shifts := distinctWithWork equal (entries.value.map Prod.snd)
  let localChoices := columns ×ˢ shifts.value
  let cells := rows ×ˢ localChoices
  let result := Counted.scan cells fun (j, i, g) =>
    let c := coefficientWithWork equal (weight j i) g entries.value
    (⟨if c.value ≠ 0 then some ⟨i, j, g⟩ else none, c.work + 5⟩ :
      Counted (Option (TranslationTerm I J X)))
  ⟨result.value.filterMap id, entries.work + shifts.work + result.work +
    8 * (rows.length + columns.length + entries.value.length + localChoices.length + cells.length + 1)⟩

private theorem filterMap_ite {P Q : Type*} (f : P → Bool) (g : P → Q) (xs : List P) :
    (xs.map fun x => if f x then some (g x) else none).filterMap id = (xs.filter f).map g := by
  simp only [List.filterMap_map, Function.comp_def, id_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

theorem termsWithWork_value [DecidableEq X] (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Counted Bit) :
    (termsWithWork equal lookupWork rows columns labels generator weight).value =
      terms rows columns labels generator (fun j i a => (weight j i a).value) := by
  simp only [termsWithWork, Counted.scan_value, distinctWithWork_value equal he, List.map_map,
    Function.comp_def, coefficientWithWork_value equal he, terms, keys, coefficient]
  let keep (p : J × I × X) :=
    decide ((labels.map fun a => if generator a = p.2.2 then (weight p.1 p.2.1 a).value else 0).sum ≠ 0)
  simpa only [keep, decide_eq_true_eq] using
    filterMap_ite keep (fun p => (⟨p.2.1, p.1, p.2.2⟩ : TranslationTerm I J X))
      (rows ×ˢ (columns ×ˢ (labels.map generator).dedup))

/-- A coefficient for a uniform charge on comparisons, lookups and local weights. -/
def sparseTermWorkFactor (a c i : ℕ) : ℕ :=
  a + (a ^ 2 + 1) + (c * (i * a)) * (a + 1) + (c + i + a + i * a + c * (i * a) + 1)

theorem termsWithWork_work_le [DecidableEq X] (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Counted Bit) (K : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y)) (hEq : ∀ x y, (equal x y).work ≤ K)
    (hLookup : lookupWork ≤ K) (hWeight : ∀ j i a, (weight j i a).work ≤ K) :
    (termsWithWork equal lookupWork rows columns labels generator weight).work ≤
      sparseTermWorkFactor labels.length rows.length columns.length * (2 * K + 10) := by
  let a := labels.length
  let c := rows.length
  let i := columns.length
  let cap := 2 * K + 10
  let entries := Counted.scan labels (fun x => ⟨(x, generator x), lookupWork + 6⟩)
  let shifts := distinctWithWork equal (entries.value.map Prod.snd)
  let localChoices := columns ×ˢ shifts.value
  let cells := rows ×ˢ localChoices
  let entry (p : J × I × X) : Counted (Option (TranslationTerm I J X)) :=
    let z := coefficientWithWork equal (weight p.1 p.2.1) p.2.2 entries.value
    ⟨if z.value ≠ 0 then some ⟨p.2.1, p.1, p.2.2⟩ else none, z.work + 5⟩
  have hEntries : entries.value.length = a := by simp [entries, a]
  have hSize : shifts.value.length ≤ a := by
    rw [distinctWithWork_value equal he, ← hEntries, ← List.length_map (f := Prod.snd)]
    exact (List.dedup_sublist _).length_le
  have hLocal : localChoices.length ≤ i * a := by
    rw [List.length_product]
    exact Nat.mul_le_mul_left _ hSize
  have hCells : cells.length ≤ c * (i * a) := by
    rw [List.length_product]
    exact Nat.mul_le_mul_left _ hLocal
  have hc : 1 ≤ cap := by dsimp [cap]; omega
  have hLoad : entries.work ≤ a * cap :=
    Counted.scan_work_le _ _ _ (fun x _ => by change lookupWork + 6 ≤ cap; dsimp [cap]; omega)
  have hDedup : shifts.work ≤ (a ^ 2 + 1) * cap := calc
    _ ≤ (entries.value.map Prod.snd).length ^ 2 * (K + 5) + 1 := distinctWithWork_work_le equal _ K hEq
    _ = a ^ 2 * (K + 5) + 1 := by rw [List.length_map, hEntries]
    _ ≤ a ^ 2 * cap + 1 * cap :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by dsimp [cap]; omega)) (by simpa only [Nat.one_mul] using hc)
    _ = _ := by rw [Nat.add_mul]
  have hCell (p : J × I × X) : (entry p).work ≤ (a + 1) * cap := calc
    _ ≤ entries.value.length * (2 * K + 4) + 1 + 5 :=
      Nat.add_le_add_right (coefficientWithWork_work_le equal _ _ _ K hEq (hWeight p.1 p.2.1)) _
    _ = a * (2 * K + 4) + 6 := by rw [hEntries]
    _ ≤ a * cap + 1 * cap :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by dsimp [cap]; omega)) (by dsimp [cap]; omega)
    _ = _ := by rw [Nat.add_mul]
  have hScan : (Counted.scan cells entry).work ≤ c * (i * a) * ((a + 1) * cap) :=
    (Counted.scan_work_le _ _ _ (fun p _ => hCell p)).trans (Nat.mul_le_mul_right _ hCells)
  have hLayout : 8 * (c + i + entries.value.length + localChoices.length + cells.length + 1) ≤
      (c + i + a + i * a + c * (i * a) + 1) * cap := by
    rw [hEntries, Nat.mul_comm 8]
    exact Nat.mul_le_mul (by omega) (by dsimp [cap]; omega)
  change entries.work + shifts.work + (Counted.scan cells entry).work +
    8 * (c + i + entries.value.length + localChoices.length + cells.length + 1) ≤ sparseTermWorkFactor a c i * cap
  calc
    _ ≤ a * cap + (a ^ 2 + 1) * cap + c * (i * a) * ((a + 1) * cap) +
        (c + i + a + i * a + c * (i * a) + 1) * cap :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLoad hDedup) hScan) hLayout
    _ = _ := by unfold sparseTermWorkFactor; ring

variable {a c i : ℕ}

private def shiftedWeightWithWork (rows : List J) (flip : A → A) (N : Matrix J J Bit)
    (H : Matrix J A Bit) (C : Matrix A I Bit) (j : J) (i : I) (u : A) : Counted Bit :=
  let flipped := flip u
  let values := Counted.scan rows (fun v => ⟨N j v * H v flipped, 7⟩)
  ⟨values.value.sum * C u i, values.work + (3 * rows.length + 4)⟩

private theorem shiftedWeightWithWork_value (rows : List J) (flip : A → A) (N : Matrix J J Bit)
    (H : Matrix J A Bit) (C : Matrix A I Bit) (j : J) (i : I) (u : A) :
    (shiftedWeightWithWork rows flip N H C j i u).value = shiftedWeight rows flip N H C j i u := by
  simp only [shiftedWeightWithWork, Counted.scan_value, shiftedWeight]

private theorem shiftedWeightWithWork_work (rows : List J) (flip : A → A) (N : Matrix J J Bit)
    (H : Matrix J A Bit) (C : Matrix A I Bit) (j : J) (i : I) (u : A) :
    (shiftedWeightWithWork rows flip N H C j i u).work = 10 * rows.length + 4 := by
  simp only [shiftedWeightWithWork, Counted.scan_work, List.map_const', List.sum_replicate_nat]
  ring

def shiftedTermsWithWork (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (rowOrder : Fin c ≃ J) (columnOrder : Fin i ≃ I) (labelOrder : Fin a ≃ A)
    (generator : A → X) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit)
    (C : Matrix A I Bit) : Counted (List (TranslationTerm I J X)) :=
  termsWithWork equal lookupWork (enumerate rowOrder) (enumerate columnOrder) (enumerate labelOrder) generator
    (shiftedWeightWithWork (enumerate rowOrder) flip N H C)

theorem shiftedTermsWithWork_value [DecidableEq X] (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (rowOrder : Fin c ≃ J) (columnOrder : Fin i ≃ I) (labelOrder : Fin a ≃ A)
    (generator : A → X) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit) (C : Matrix A I Bit) :
    (shiftedTermsWithWork equal lookupWork rowOrder columnOrder labelOrder generator flip N H C).value =
      shiftedTerms rowOrder columnOrder labelOrder generator flip N H C := by
  simp only [shiftedTermsWithWork, termsWithWork_value equal lookupWork he, shiftedWeightWithWork_value, shiftedTerms]

theorem shiftedTermsWithWork_work_le [DecidableEq X] (equal : X → X → Counted Bool) (lookupWork : ℕ)
    (he : ∀ x y, (equal x y).value = decide (x = y))
    (rowOrder : Fin c ≃ J) (columnOrder : Fin i ≃ I) (labelOrder : Fin a ≃ A)
    (generator : A → X) (flip : A → A) (N : Matrix J J Bit) (H : Matrix J A Bit) (C : Matrix A I Bit)
    (K : ℕ) (hEq : ∀ x y, (equal x y).work ≤ K) (hLookup : lookupWork ≤ K) (hWeight : 10 * c + 4 ≤ K) :
    (shiftedTermsWithWork equal lookupWork rowOrder columnOrder labelOrder generator flip N H C).work ≤
      sparseTermWorkFactor a c i * (2 * K + 10) := by
  simpa only [shiftedTermsWithWork, enumerate, List.length_map, List.length_finRange] using
    termsWithWork_work_le equal lookupWork (enumerate rowOrder) (enumerate columnOrder) (enumerate labelOrder)
      generator (shiftedWeightWithWork (enumerate rowOrder) flip N H C) K he hEq hLookup
      (fun j i u => by simpa only [shiftedWeightWithWork_work, enumerate, List.length_map, List.length_finRange] using
        hWeight)

end QLDPCEncoding.OrderedTranslationTerms
