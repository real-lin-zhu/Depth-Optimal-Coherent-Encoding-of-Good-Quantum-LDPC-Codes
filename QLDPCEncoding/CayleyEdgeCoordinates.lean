import QLDPCEncoding.BinaryKernelElimination
import QLDPCEncoding.ElementaryExtension

/-!
# Coordinates for the edge code and its dual

Given ordered edge and check addresses, build the actual binary check table
of the bipartite Cayley seed. Elimination supplies ordered basis columns and
free coordinates. Each evaluation label is then a row of the column table.
-/

namespace QLDPCEncoding.CayleyEdgeCoordinates

open BinaryKernelElimination

variable {A C H : Type*} [Group H] [DecidableEq H]
variable {n m : ℕ}

def entry (s : A → H) (P : Matrix C A Bit) (r : Bool × C × H) (e : A × H) : Bit :=
  if e.2 = (if r.1 then r.2.2 * (s e.1)⁻¹ else r.2.2) then P r.2.1 e.1 else 0

def row (edges : Fin n ≃ A × H) (s : A → H) (P : Matrix C A Bit)
    (r : Bool × C × H) : Word n :=
  Vector.ofFn (fun i => entry s P r (edges i))

def rows (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
    (s : A → H) (P : Matrix C A Bit) : List (Word n) :=
  (List.finRange m).map (fun i => row edges s P (checks i))

def table (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
    (s : A → H) (P : Matrix C A Bit) : State n :=
  kernelColumns (rows edges checks s P)

variable [Fintype H]

theorem rows_length [Fintype C] (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
    (s : A → H) (P : Matrix C A Bit) :
    (rows edges checks s P).length = 2 * Fintype.card C * Fintype.card H := by
  calc
    _ = m := by simp [rows]
    _ = _ := by
      simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Nat.mul_assoc]
        using Fintype.card_congr checks

variable [Fintype A]

theorem table_size_le (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
    (s : A → H) (P : Matrix C A Bit) :
    (table edges checks s P).size ≤ Fintype.card A * Fintype.card H := by
  calc
    _ ≤ n := kernelColumns_size_le (rows edges checks s P)
    _ = _ := by simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr edges

variable [DecidableEq A]

theorem row_check (edges : Fin n ≃ A × H) (s : A → H) (P : Matrix C A Bit)
    (r : Bool × C × H) (v : Bits (Fin n)) :
    check (row edges s P r) v =
      cayleyEdgeChecks s (Matrix.toLin' P) (fun e => v (edges.symm e)) r := by
  calc
    _ = ∑ i, entry s P r (edges i) * v i := by simp [check, row, word]
    _ = ∑ e : A × H, entry s P r e * v (edges.symm e) := by
      rw [← Equiv.sum_comp edges (fun e => entry s P r e * v (edges.symm e))]
      simp
    _ = ∑ a, P r.2.1 a * v (edges.symm (a, if r.1 then r.2.2 * (s a)⁻¹ else r.2.2)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp [entry, ite_mul]
    _ = _ := rfl

theorem mem_range_table (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
    (s : A → H) (P : Matrix C A Bit) (v : Bits (Fin n)) :
    v ∈ LinearMap.range (combine (table edges checks s P).columns) ↔
      (fun e => v (edges.symm e)) ∈ cayleyEdgeCode s (Matrix.toLin' P) := by
  change v ∈ LinearMap.range (combine (kernelColumns (rows edges checks s P)).columns) ↔ _
  rw [(kernelColumns_spec (rows edges checks s P)).2]
  rw [cayleyEdgeCode, LinearMap.mem_ker]
  constructor
  · intro h
    funext r
    have hm : row edges s P (checks (checks.symm r)) ∈ rows edges checks s P :=
      List.mem_map.mpr ⟨checks.symm r, List.mem_finRange _, rfl⟩
    simpa [row_check] using h _ hm
  · intro h r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    rw [row_check, h]
    rfl

variable (edges : Fin n ≃ A × H) (checks : Fin m ≃ Bool × C × H)
variable (s : A → H) (P : Matrix C A Bit)

private def encode :
    Bits (Fin (table edges checks s P).size) →ₗ[Bit] cayleyEdgeCode s (Matrix.toLin' P) where
  toFun c := ⟨fun e => combine (table edges checks s P).columns c (edges.symm e),
    (mem_range_table edges checks s P _).mp (LinearMap.mem_range_self _ _)⟩
  map_add' x y := by
    apply Subtype.ext
    funext e
    change combine (table edges checks s P).columns (x + y) (edges.symm e) = _
    rw [map_add]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    funext e
    change combine (table edges checks s P).columns (a • x) (edges.symm e) = _
    rw [map_smul]
    rfl

def read (z : cayleyEdgeCode s (Matrix.toLin' P)) : Bits (Fin (table edges checks s P).size) :=
  fun i => z.val (edges (table edges checks s P).free[i.val])

private theorem read_encode (c : Bits (Fin (table edges checks s P).size)) :
    read edges checks s P (encode edges checks s P c) = c := by
  funext i
  change combine (table edges checks s P).columns c
    (edges.symm (edges (table edges checks s P).free[i.val])) = c i
  rw [Equiv.symm_apply_apply]
  exact kernelColumns_read (rows edges checks s P) c i

/-- The codeword coordinates are recovered by literal reads at the free edges. -/
def coefficients :
    Bits (Fin (table edges checks s P).size) ≃ₗ[Bit] cayleyEdgeCode s (Matrix.toLin' P) where
  __ := encode edges checks s P
  invFun := read edges checks s P
  left_inv := read_encode edges checks s P
  right_inv z := by
    have h : (fun i => z.val (edges i)) ∈
        LinearMap.range (combine (table edges checks s P).columns) :=
      (mem_range_table edges checks s P _).mpr (by convert z.property using 1; simp)
    obtain ⟨c, hc⟩ := h
    have he : encode edges checks s P c = z := by
      apply Subtype.ext
      funext e
      simpa [encode] using congrFun hc (edges.symm e)
    rw [← he, read_encode]
    rfl

theorem coefficients_symm_apply (z : cayleyEdgeCode s (Matrix.toLin' P))
    (i : Fin (table edges checks s P).size) :
    (coefficients edges checks s P).symm z i = z.val (edges (table edges checks s P).free[i.val]) :=
  rfl

theorem coefficients_single_apply (i : Fin (table edges checks s P).size) (e : A × H) :
    (coefficients edges checks s P (Pi.single i 1)).val e =
      word (table edges checks s P).columns[i.val] (edges.symm e) := by
  change combine (table edges checks s P).columns (Pi.single i 1) (edges.symm e) = _
  rw [combine_single]

def dualCoordinates (f : CayleyEdgeDual s (Matrix.toLin' P)) :
    Bits (Fin (table edges checks s P).size) :=
  fun i => Multiplicative.toAdd f (coefficients edges checks s P (Pi.single i 1))

/-- A lifted edge label has the actual edge evaluation row as its dual address. -/
theorem dualCoordinates_evaluation (e : A × H) (i : Fin (table edges checks s P).size) :
    dualCoordinates edges checks s P (cayleyEdgeEvaluation s (Matrix.toLin' P) e.1 e.2) i =
      word (table edges checks s P).columns[i.val] (edges.symm e) :=
  coefficients_single_apply edges checks s P i e

private theorem dual_apply (f : CayleyEdgeDual s (Matrix.toLin' P))
    (z : cayleyEdgeCode s (Matrix.toLin' P)) :
    Multiplicative.toAdd f z =
      QEC.Coding.wordPairing (dualCoordinates edges checks s P f)
        ((coefficients edges checks s P).symm z) := by
  let E := coefficients edges checks s P
  let c := E.symm z
  calc
    Multiplicative.toAdd f z = Multiplicative.toAdd f (E c) := by simp [E, c]
    _ = Multiplicative.toAdd f (E (∑ i, Pi.single i (c i))) := by
      rw [QEC.Coding.word_eq_sum_single]
    _ = ∑ i, Multiplicative.toAdd f (E (Pi.single i (c i))) := by rw [map_sum, map_sum]
    _ = _ := by
      change _ = ∑ i, dualCoordinates edges checks s P f i * c i
      apply Finset.sum_congr rfl
      intro i _
      have he : (Pi.single i (c i) : Bits _) = c i • Pi.single i 1 := by
        funext j
        simp [Pi.single_apply, mul_ite]
      rw [he, map_smul, map_smul]
      exact mul_comm _ _

/-- A dual address contains the evaluations on all ordered basis columns. -/
def dualEquiv :
    CayleyEdgeDual s (Matrix.toLin' P) ≃ Bits (Fin (table edges checks s P).size) where
  toFun := dualCoordinates edges checks s P
  invFun d := Multiplicative.ofAdd
    ((QEC.Coding.wordPairing d).comp (coefficients edges checks s P).symm.toLinearMap)
  left_inv f := by
    apply Multiplicative.toAdd.injective
    apply LinearMap.ext
    intro z
    exact (dual_apply edges checks s P f z).symm
  right_inv d := by
    funext i
    change QEC.Coding.wordPairing d
      ((coefficients edges checks s P).symm (coefficients edges checks s P (Pi.single i 1))) = d i
    rw [LinearEquiv.symm_apply_apply]
    simp [dotProduct, Pi.single_apply, mul_ite, eq_comm]

/-- The entry reads one shifted basis column at one free coordinate. -/
def shiftMatrix (h : H) :
    Matrix (Fin (table edges checks s P).size) (Fin (table edges checks s P).size) Bit :=
  let basis := table edges checks s P
  fun i j =>
    let e := edges basis.free[j.val]
    word basis.columns[i.val] (edges.symm (e.1, h * e.2))

theorem dualCoordinates_action (h : H) (f : CayleyEdgeDual s (Matrix.toLin' P)) :
    dualCoordinates edges checks s P (cayleyEdgeDualAction s (Matrix.toLin' P) h f) =
      (shiftMatrix edges checks s P h).mulVec (dualCoordinates edges checks s P f) := by
  funext i
  change Multiplicative.toAdd f (cayleyEdgeCodeTranslation s (Matrix.toLin' P) h⁻¹
    (coefficients edges checks s P (Pi.single i 1))) = _
  rw [dual_apply]
  change (∑ j, dualCoordinates edges checks s P f j *
    (coefficients edges checks s P).symm (cayleyEdgeCodeTranslation s (Matrix.toLin' P) h⁻¹
      (coefficients edges checks s P (Pi.single i 1))) j) =
    ∑ j, shiftMatrix edges checks s P h i j * dualCoordinates edges checks s P f j
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficients_symm_apply]
  let e := edges (table edges checks s P).free[j.val]
  change dualCoordinates edges checks s P f j *
    (coefficients edges checks s P (Pi.single i 1)).val (e.1, (h⁻¹)⁻¹ * e.2) =
    shiftMatrix edges checks s P h i j * dualCoordinates edges checks s P f j
  rw [inv_inv, coefficients_single_apply, mul_comm]
  rfl

def extensionEquiv :
    CayleyEdgeExtension s (Matrix.toLin' P) ≃ Bits (Fin (table edges checks s P).size) × H :=
  SemidirectProduct.equivProd.trans ((dualEquiv edges checks s P).prodCongr (Equiv.refl H))

/-- The product uses a binary matrix-vector multiply, an XOR and one seed product. -/
theorem extensionEquiv_mul (g g' : CayleyEdgeExtension s (Matrix.toLin' P)) :
    extensionEquiv edges checks s P (g * g') =
      (dualCoordinates edges checks s P g.left +
        (shiftMatrix edges checks s P g.right).mulVec (dualCoordinates edges checks s P g'.left),
        g.right * g'.right) := by
  apply Prod.ext
  · rw [← dualCoordinates_action]
    rfl
  · rfl

theorem extensionEquiv_inv (g : CayleyEdgeExtension s (Matrix.toLin' P)) :
    extensionEquiv edges checks s P g⁻¹ =
      ((shiftMatrix edges checks s P g.right⁻¹).mulVec (dualCoordinates edges checks s P g.left),
        g.right⁻¹) := by
  have hsquare : g.left * g.left = 1 := by
    simpa only [pow_two] using cayleyEdgeDual_sq s (Matrix.toLin' P) g.left
  have hinv : g.left⁻¹ = g.left := inv_eq_of_mul_eq_one_left hsquare
  apply Prod.ext
  · change dualCoordinates edges checks s P g⁻¹.left = _
    rw [SemidirectProduct.inv_left, hinv, dualCoordinates_action]
  · rfl

end QLDPCEncoding.CayleyEdgeCoordinates
