import QLDPCEncoding.RowInterpolation
import QLDPCEncoding.SuffixCircuit

namespace QLDPCEncoding.AdditiveFFT.Suffix
open BinaryKernelElimination

variable {m n : ℕ}

/-- Delete the constraints at rows whose variable does not occur
in this suffix mask by making those rows zero. -/
def masked (M : Matrix (Fin m) (Fin n) Bit) (active : Fin m → Bool) :
    Matrix (Fin m) (Fin n) Bit :=
  fun i j => if active i then M i j else 0

def residual (M : Matrix (Fin m) (Fin n) Bit) (A : Columns n m) (j : Fin m) : Word m :=
  Vector.ofFn fun i => (Pi.single j 1 : Bits (Fin m)) i +
    ((List.finRange n).map (fun k => M i k * word A[j.val] k)).sum

theorem residual_value (M : Matrix (Fin m) (Fin n) Bit) (A : Columns n m) (j : Fin m) :
    word (residual M A j) = Pi.single j 1 + M.mulVec (word A[j.val]) := by
  funext i
  simp [word,residual,Matrix.mulVec,dotProduct,Fin.sum_univ_def]

/-- First materialize the shared columns. Then compute all residuals
by dot products, without solving the system again. -/
def tables (M : Matrix (Fin m) (Fin n) Bit) (active : Fin m → Bool) :
    Counted (Columns n m × Columns m m) :=
  let a := sectionColumns (masked M active) active
  ⟨(a.value,Vector.ofFn (residual M a.value)),a.work + m*(m*(5*n+3))⟩

theorem tables_work (M : Matrix (Fin m) (Fin n) Bit) (active : Fin m → Bool) :
    (tables M active).work ≤ m*solveBudget m n + m*(m*(5*n+3)) :=
  Nat.add_le_add_right (section_work _ _) _

variable {U R T : Type} [DecidableEq U] [DecidableEq R] [DecidableEq T]
    (rows : Fin m ≃ R) (cols : Fin n ≃ T) (assign : R → U) (S : Finset U)

def flags : Fin m → Bool := fun i => decide (assign (rows i) ∈ S)

/-- Read only residual rows with a physical output wire. -/
def readMatrix (data : Columns n m × Columns m m) :
    Matrix (Children (T := T) assign S) R Bit :=
  fun i j => Sum.elim
    (fun t => word data.1[(rows.symm j).val] (cols.symm t))
    (fun r => word data.2[(rows.symm j).val] (rows.symm r.val)) i

noncomputable section
variable (C : Bits T →ₗ[Bit] Bits R)

def orderedMatrix : Matrix (Fin m) (Fin n) Bit :=
  LinearMap.toMatrix' ((LinearMap.funLeft Bit Bit rows).comp
    (C.comp (LinearMap.funLeft Bit Bit cols.symm)))

omit [DecidableEq R] [DecidableEq T] in
theorem masked_eq :
    masked (orderedMatrix rows cols C) (flags rows assign S) =
      restrictedMatrix rows cols C (flags rows assign S) := by
  ext i j
  simp only [masked,orderedMatrix,restrictedMatrix,LinearMap.toMatrix'_apply,
    LinearMap.comp_apply,mask_value]

theorem shared_column (j : R) :
    let data := (tables (orderedMatrix rows cols C) (flags rows assign S)).value
    let y := sharedMap assign C rows cols S (Pi.single j 1)
    word data.1[(rows.symm j).val] = fun i => y (cols i) := by
  intro data y
  have he : LinearMap.funLeft Bit Bit rows (Pi.single j 1) =
      Pi.single (rows.symm j) 1 := by
    funext i
    change (Pi.single j 1 : Bits R) (rows i) = _
    simp [Pi.single_apply,Equiv.eq_symm_apply]
  dsimp only [data,tables]
  rw [masked_eq]
  funext i
  unfold y sharedMap orderedSection
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,combine_single]
  change _ = word _ (cols.symm (cols i))
  rw [Equiv.symm_apply_apply]
  rfl

theorem residual_column (j : R) :
    let data := (tables (orderedMatrix rows cols C) (flags rows assign S)).value
    let y := sharedMap assign C rows cols S (Pi.single j 1)
    word data.2[(rows.symm j).val] = fun i => (Pi.single j 1 : Bits R) (rows i) +
      C y (rows i) := by
  intro data y
  have he : data.2[(rows.symm j).val] =
      residual (orderedMatrix rows cols C) data.1 (rows.symm j) := by
    simp [data,tables]
  rw [he,residual_value,shared_column rows cols assign S C j,orderedMatrix,
    LinearMap.toMatrix'_mulVec]
  funext i
  change (Pi.single (rows.symm j) 1 : Bits (Fin m)) i +
    C (fun t => y (cols (cols.symm t))) (rows i) = _
  simp [Pi.single_apply,Equiv.eq_symm_apply]

theorem tables_correct [Fintype R] :
    readMatrix rows cols assign S
      (tables (orderedMatrix rows cols C) (flags rows assign S)).value =
      LinearMap.toMatrix' (childrenMap assign S C (sharedMap assign C rows cols S)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  cases i with
  | inl t =>
    dsimp only [readMatrix,Sum.elim_inl]
    simp only [shared_column,Equiv.apply_symm_apply]
    rfl
  | inr r =>
    dsimp only [readMatrix,Sum.elim_inr]
    simp only [residual_column,Equiv.apply_symm_apply]
    rfl

end
end QLDPCEncoding.AdditiveFFT.Suffix
