import QLDPCEncoding.Counted
import QLDPCEncoding.ListTraversalWork
import QLDPCEncoding.NativeEncoderCompilation
import QLDPCEncoding.OrdinalTableWork
import QLDPCEncoding.OrderedNativeChecks

/-!
# Address arithmetic in the native check and circuit lists

These scans evaluate the address operation at each corner and translation
gate. They carry the arithmetic work through the same row and layer orders
used by the certified compiler.
-/

namespace QLDPCEncoding

open CNOTProgram
open OrderedTranslationTerms (enumerate shiftedTerms)
open QEC.Coding

namespace OrderedNativeChecks

variable {A B C D X : Type} {a b m : ℕ}
variable (mul : X → X → Counted X) (genL : A → X) (genR : B → X)
  (flipL : A → A) (flipR : B → B) (as : Fin a ≃ A) (bs : Fin b ≃ B)

private def cornerWithWork (l r : Bool) (p : Face A B X) : Counted (Face A B X) := do
  let x ← if l then mul (genL p.1) p.2.2 else pure p.2.2
  let y ← if r then mul x (genR p.2.1) else pure x
  pure (if l then flipL p.1 else p.1, if r then flipR p.2.1 else p.2.1, y)

private theorem cornerWithWork_value (l r : Bool) (p : Face A B X) :
    (cornerWithWork mul genL genR flipL flipR l r p).value =
      NativeCheckEmission.cornerAddress (fun x y => (mul x y).value) genL genR flipL flipR l r p := by
  cases l <;> cases r <;> rfl

private theorem cornerWithWork_work_le (K : ℕ) (h : ∀ x y, (mul x y).work ≤ K)
    (l r : Bool) (p : Face A B X) :
    (cornerWithWork mul genL genR flipL flipR l r p).work ≤ 2 * K := by
  cases l <;> cases r <;> simp [cornerWithWork]
  all_goals first
    | exact (h _ _).trans (Nat.le_mul_of_pos_left K (by decide))
    | simpa only [two_mul] using Nat.add_le_add (h _ _) (h _ _)

def rowWithWork (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) : Counted ((Bool × Face C D X) × List (Face A B X)) :=
  let sides := corner i.1
  let left := (enumerate as).filter (fun a => decide (u i.2.1 a ≠ 0))
  let right := (enumerate bs).filter (fun b => decide (v i.2.2.1 b ≠ 0))
  Prod.mk i <$> Counted.scan (left ×ˢ right) (fun (a, b) =>
    cornerWithWork mul genL genR flipL flipR sides.1 sides.2 (a, b, i.2.2.2))

def emitRowsWithWork (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    Counted (List ((Bool × Face C D X) × List (Face A B X))) :=
  Counted.scan (enumerate order) (rowWithWork mul genL genR flipL flipR as bs corner u v)

theorem rowWithWork_value (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) :
    (rowWithWork mul genL genR flipL flipR as bs corner u v i).value =
      (i, rowSupport (fun x y => (mul x y).value) genL genR flipL flipR as bs corner u v i) := by
  simp only [rowWithWork, Counted.map_value, Counted.scan_value, rowSupport, NativeCheckEmission.support]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, b⟩ _
  exact cornerWithWork_value mul genL genR flipL flipR _ _ _

theorem rowWithWork_work_le (K : ℕ) (h : ∀ x y, (mul x y).work ≤ K)
    (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) :
    (rowWithWork mul genL genR flipL flipR as bs corner u v i).work ≤ a * b * (2 * K) := by
  simp only [rowWithWork, Counted.map_work]
  apply (Counted.scan_work_le _ _ (2 * K) ?_).trans
  · apply Nat.mul_le_mul_right
    rw [List.length_product]
    simpa only [enumerate, List.length_map, List.length_finRange] using
      Nat.mul_le_mul (List.length_filter_le _ (enumerate as))
        (List.length_filter_le _ (enumerate bs))
  rintro ⟨a, b⟩ _
  exact cornerWithWork_work_le mul genL genR flipL flipR K h _ _ _

private def localSupportWithWork {L : Type} {n : ℕ} (order : Fin n ≃ L) (u : Bits L) : Counted (List L) := do
  let labels ← Counted.listOfFnWithWork (fun i => ⟨order i, 4⟩)
  Counted.filterMapWithWork labels (fun a => ⟨if u a ≠ 0 then some a else none, 4⟩)

private theorem filterMap_nonzero {L : Type} (u : Bits L) (labels : List L) :
    (labels.filterMap fun a => if u a ≠ 0 then some a else none) =
      labels.filter (fun a => decide (u a ≠ 0)) := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.filterMap_cons, List.filter_cons, ih]
    by_cases ha : u a ≠ 0 <;> simp [ha]

private theorem localSupportWithWork_value {L : Type} {n : ℕ} (order : Fin n ≃ L) (u : Bits L) :
    (localSupportWithWork order u).value = (enumerate order).filter (fun a => decide (u a ≠ 0)) := by
  simp only [localSupportWithWork, Counted.bind_value, Counted.listOfFnWithWork_value,
    Counted.filterMapWithWork_value, filterMap_nonzero, enumerate, List.finRange, List.map_ofFn]
  rfl

private def localSupportWork (n : ℕ) : ℕ :=
  (n + 1) * (4 + Counted.tableControlWork n) + (13 * n + 2)

private theorem localSupportWithWork_work_le {L : Type} {n : ℕ} (order : Fin n ≃ L) (u : Bits L) :
    (localSupportWithWork order u).work ≤ localSupportWork n := by
  let labels := Counted.listOfFnWithWork (fun i => (⟨order i, 4⟩ : Counted L))
  let visit (a : L) : Counted (Option L) := ⟨if u a ≠ 0 then some a else none, 4⟩
  have hLabels : labels.work ≤ (n + 1) * (4 + Counted.tableControlWork n) :=
    Counted.listOfFnWithWork_work_le _ 4 (fun _ => Nat.le_refl _)
  have hFilter := Counted.filterMapWithWork_work_le labels.value visit 4 (fun _ _ => Nat.le_refl _)
  have hLen : labels.value.length = n := by simp only [labels, Counted.listOfFnWithWork_value, List.length_ofFn]
  change labels.work + (Counted.filterMapWithWork labels.value visit).work ≤ localSupportWork n
  rw [hLen] at hFilter
  exact Nat.add_le_add hLabels (by simpa only [Nat.mul_comm n 13] using hFilter)

/-- Local labels, nonzero tests, pair traversal, and construction of a row. -/
def rowTraversalWork (a b : ℕ) : ℕ :=
  localSupportWork a + localSupportWork b + (17 * (a * b) + 3 * a + 6)

/-- Construct the support in the reference order with counted traversals. -/
def rowWithTraversalWork (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) : Counted ((Bool × Face C D X) × List (Face A B X)) :=
  let sides := corner i.1
  let left := localSupportWithWork as (u i.2.1)
  let right := localSupportWithWork bs (v i.2.2.1)
  let support := Counted.productMapWithWork left.value right.value fun a b =>
    let site := cornerWithWork mul genL genR flipL flipR sides.1 sides.2 (a, b, i.2.2.2)
    ⟨site.value, site.work + 8⟩
  ⟨(i, support.value), left.work + right.work + support.work + 4⟩

theorem rowWithTraversalWork_value (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) :
    (rowWithTraversalWork mul genL genR flipL flipR as bs corner u v i).value =
      (i, rowSupport (fun x y => (mul x y).value) genL genR flipL flipR as bs corner u v i) := by
  simp only [rowWithTraversalWork, localSupportWithWork_value, Counted.productMapWithWork_value,
    cornerWithWork_value, rowSupport, NativeCheckEmission.support]

theorem rowWithTraversalWork_work_le (K : ℕ) (h : ∀ x y, (mul x y).work ≤ K)
    (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) :
    (rowWithTraversalWork mul genL genR flipL flipR as bs corner u v i).work ≤
      a * b * (2 * K) + rowTraversalWork a b := by
  let left := localSupportWithWork as (u i.2.1)
  let right := localSupportWithWork bs (v i.2.2.1)
  let visit (a : A) (b : B) : Counted (Face A B X) :=
    let site := cornerWithWork mul genL genR flipL flipR (corner i.1).1 (corner i.1).2 (a, b, i.2.2.2)
    ⟨site.value, site.work + 8⟩
  have hl : left.value.length ≤ a := by
    simpa only [left, localSupportWithWork_value, enumerate, List.length_map, List.length_finRange] using
      List.length_filter_le (fun x => decide (u i.2.1 x ≠ 0)) (enumerate as)
  have hr : right.value.length ≤ b := by
    simpa only [right, localSupportWithWork_value, enumerate, List.length_map, List.length_finRange] using
      List.length_filter_le (fun x => decide (v i.2.2.1 x ≠ 0)) (enumerate bs)
  have hVisit (a : A) (b : B) : (visit a b).work ≤ 2 * K + 8 :=
    Nat.add_le_add_right (cornerWithWork_work_le mul genL genR flipL flipR K h _ _ _) _
  have hSupport : (Counted.productMapWithWork left.value right.value visit).work ≤
      a * b * (2 * K + 8 + 9) + 3 * a + 2 :=
    (Counted.productMapWithWork_work_le _ _ _ _ (fun a _ b _ => hVisit a b)).trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hr))
        (Nat.mul_le_mul_left _ hl)) _)
  change left.work + right.work + (Counted.productMapWithWork left.value right.value visit).work + 4 ≤ _
  calc
    _ ≤ localSupportWork a + localSupportWork b + (a * b * (2 * K + 8 + 9) + 3 * a + 2) + 4 :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (localSupportWithWork_work_le as _) (localSupportWithWork_work_le bs _)) hSupport) _
    _ = _ := by dsimp only [rowTraversalWork]; ring

theorem emitRowsWithWork_value (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    (emitRowsWithWork mul genL genR flipL flipR as bs order corner u v).value =
      emitRows (fun x y => (mul x y).value) genL genR flipL flipR as bs order corner u v := by
  simp only [emitRowsWithWork, Counted.scan_value, emitRows, rowWithWork_value]

theorem emitRowsWithWork_work_le (K : ℕ) (h : ∀ x y, (mul x y).work ≤ K)
    (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    (emitRowsWithWork mul genL genR flipL flipR as bs order corner u v).work ≤
      m * (a * b * (2 * K)) := by
  unfold emitRowsWithWork
  have hw := Counted.scan_work_le (enumerate order)
    (rowWithWork mul genL genR flipL flipR as bs corner u v) (a * b * (2 * K))
    (fun i _ => rowWithWork_work_le mul genL genR flipL flipR as bs K h corner u v i)
  simpa only [enumerate, List.length_map, List.length_finRange] using hw

end OrderedNativeChecks

namespace OrderedInverseCircuit

open OrderedTranslationGates

variable {I J X : Type} {n j : ℕ}
variable (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool)

def edgeWithWork {S : Type} (term : TranslationTerm S J X) (x : X) :
    Counted (Edge S J X) := do
  let y ← if right then do
      let shift ← inv term.shift
      mul x shift
    else mul term.shift x
  pure ((term.destination, y), (term.source, x))

theorem edgeWithWork_value {S : Type} (term : TranslationTerm S J X) (x : X) :
    (edgeWithWork mul inv right term x).value =
      edge (fun x y => (mul x y).value) (fun x => (inv x).value) right term x := by
  cases right <;> rfl

theorem edgeWithWork_work_le (K : ℕ) (hm : ∀ x y, (mul x y).work ≤ K)
    (hi : ∀ x, (inv x).work ≤ K) {S : Type} (term : TranslationTerm S J X) (x : X) :
    (edgeWithWork mul inv right term x).work ≤ 2 * K := by
  cases right <;> simp [edgeWithWork]
  · exact (hm _ _).trans (Nat.le_mul_of_pos_left K (by decide))
  · simpa only [two_mul] using Nat.add_le_add (hi _) (hm _ _)

private def emitWithWork (rowOrder : Fin j ≃ J) (addressOrder : Fin n ≃ X) :
    Instruction I J X → Counted (List (CNOT (Wires (I × X) (J × X))))
  | .load term => (List.map loadGate) <$> Counted.scan (enumerate addressOrder) (edgeWithWork mul inv right term)
  | .bank b term => (List.map (bankGate b)) <$>
      Counted.scan (enumerate addressOrder) (edgeWithWork mul inv right term)
  | .read b => pure ((readEdges rowOrder addressOrder).map (readGate b))

private theorem emitWithWork_value (rows : Fin j ≃ J) (addresses : Fin n ≃ X)
    (l : Instruction I J X) :
    (emitWithWork mul inv right rows addresses l).value =
      emit rows addresses (fun x y => (mul x y).value) (fun x => (inv x).value) right l := by
  cases l <;> simp only [emitWithWork, Counted.map_value, Counted.scan_value, edgeWithWork_value,
    Counted.pure_value, emit, edges]

private theorem emitWithWork_work_le (rows : Fin j ≃ J) (addresses : Fin n ≃ X) (K : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ x, (inv x).work ≤ K) (l : Instruction I J X) :
    (emitWithWork mul inv right rows addresses l).work ≤
      (emitWithWork mul inv right rows addresses l).value.length * (2 * K) := by
  have h {S : Type} (term : TranslationTerm S J X) :
      (Counted.scan (enumerate addresses) (edgeWithWork mul inv right term)).work ≤
        (enumerate addresses).length * (2 * K) :=
    Counted.scan_work_le _ _ _ (fun x _ => edgeWithWork_work_le mul inv right K hm hi term x)
  cases l with
  | load term =>
    simpa only [emitWithWork, Counted.map_work, Counted.map_value, Counted.scan_value,
      List.length_map] using h term
  | bank b term =>
    simpa only [emitWithWork, Counted.map_work, Counted.map_value, Counted.scan_value,
      List.length_map] using h term
  | read b =>
    exact Nat.zero_le _

def emitScheduleWithWork (rows : Fin j ≃ J) (addresses : Fin n ≃ X)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    Counted (List (List (CNOT (Wires (I × X) (J × X))))) :=
  Counted.scan (schedule U V T) (emitWithWork mul inv right rows addresses)

theorem emitScheduleWithWork_value (rows : Fin j ≃ J) (addresses : Fin n ≃ X)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    (emitScheduleWithWork mul inv right rows addresses U V T).value =
      emitSchedule rows addresses (fun x y => (mul x y).value) (fun x => (inv x).value) right U V T := by
  simp only [emitScheduleWithWork, Counted.scan_value, emitWithWork_value, emitSchedule]

theorem emitScheduleWithWork_work_le (rows : Fin j ≃ J) (addresses : Fin n ≃ X) (K : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ x, (inv x).work ≤ K)
    (U : List (TranslationTerm J J X)) (V : List (TranslationTerm I J X)) (T : ℕ) :
    let out := emitScheduleWithWork mul inv right rows addresses U V T
    out.work ≤ out.value.flatten.length * (2 * K) := by
  dsimp only [emitScheduleWithWork]
  rw [Counted.scan_value, List.length_flatten, List.map_map, ← List.sum_map_mul_right]
  exact Counted.scan_work_le_sum _ _ _ (fun l _ =>
    emitWithWork_work_le mul inv right rows addresses K hm hi l)

end OrderedInverseCircuit

namespace NativeEncoderCompilation

variable {A C X : Type} {n : ℕ} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq X]

def emitLocalInverseWithWork (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : Fin n ≃ X)
    (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    Counted (List (List (CNOT (Wires (↥localData.layout.inputLabels × X) (C × X))))) :=
  OrderedInverseCircuit.emitScheduleWithWork mul inv right data.rowOrder order
    (shiftedTerms data.rowOrder data.rowOrder data.labelOrder data.generator localData.flip
      data.normalizer localData.check (localData.localChange.submatrix id localData.layout.second))
    (shiftedTerms data.rowOrder data.inputOrder data.labelOrder data.generator localData.flip
      data.normalizer localData.check (localData.localChange.submatrix id Subtype.val)) T

theorem emitLocalInverseWithWork_value (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : Fin n ≃ X)
    (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T : ℕ) :
    (emitLocalInverseWithWork localData data order mul inv right T).value =
      emitLocalInverse localData data order (fun x y => (mul x y).value) (fun x => (inv x).value) right T := by
  simp only [emitLocalInverseWithWork, OrderedInverseCircuit.emitScheduleWithWork_value,
    emitLocalInverse, OrderedInverseCircuit.emitNativeInverse]

theorem emitLocalInverseWithWork_work_le (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : Fin n ≃ X)
    (mul : X → X → Counted X) (inv : X → Counted X) (right : Bool) (T K : ℕ)
    (hm : ∀ x y, (mul x y).work ≤ K) (hi : ∀ x, (inv x).work ≤ K) :
    let out := emitLocalInverseWithWork localData data order mul inv right T
    out.work ≤ out.value.flatten.length * (2 * K) :=
  OrderedInverseCircuit.emitScheduleWithWork_work_le mul inv right data.rowOrder order K hm hi _ _ T

end NativeEncoderCompilation

end QLDPCEncoding
