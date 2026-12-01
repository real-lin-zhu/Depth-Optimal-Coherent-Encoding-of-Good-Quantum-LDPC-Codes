import QLDPCEncoding.CongruenceFiltration
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The first-order congruence layer

At consecutive levels the elements over the identity have the form
`1 + 2^(s+1) X` for binary matrices `X`. The determinant condition is
trace zero and multiplication adds their binary entries.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private def layerScalar (s : ℕ) : Coeff (s + 1) := ((2 ^ (s + 1) : ℕ) : Coeff (s + 1))

private theorem layerScalar_sq (s : ℕ) : layerScalar s ^ 2 = 0 := by
  unfold layerScalar
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
  exact pow_dvd_pow _ (by omega)

private theorem layerScalar_ne_zero (s : ℕ) : layerScalar s ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have hlt : 2 ^ (s + 1) < 2 ^ (s + 1 + 1) := by
    rw [pow_succ (2 : ℕ) (s + 1)]
    have hpos : 0 < 2 ^ (s + 1) := by positivity
    omega
  rw [ZMod.val_zero] at hv
  change (((2 ^ (s + 1) : ℕ) : Coeff (s + 1))).val = 0 at hv
  rw [ZMod.val_natCast_of_lt hlt] at hv
  exact (by positivity : 0 < (2 : ℕ) ^ (s + 1)).ne' hv

/-- The high binary digit, included additively at the next level. -/
def liftLayerBit (s : ℕ) : ZMod 2 →+ Coeff (s + 1) where
  toFun x := ((2 ^ (s + 1) * x.val : ℕ) : Coeff (s + 1))
  map_zero' := by simp
  map_add' x y := by
    rcases bit_cases x with rfl | rfl
    · simp
    · rcases bit_cases y with rfl | rfl
      · simp
      · rw [show (1 + 1 : ZMod 2) = 0 by decide, ZMod.val_zero,
          show (1 : ZMod 2).val = 1 by decide, Nat.mul_zero, Nat.mul_one,
          Nat.cast_zero, ← Nat.cast_add, ← Nat.mul_two, ← pow_succ (2 : ℕ) (s + 1), ZMod.natCast_self]

private theorem liftLayerBit_one (s : ℕ) : liftLayerBit s 1 = layerScalar s := by
  change ((2 ^ (s + 1) * (1 : ZMod 2).val : ℕ) : Coeff (s + 1)) = _
  rw [show (1 : ZMod 2).val = 1 by decide, Nat.mul_one]
  rfl

theorem liftLayerBit_injective (s : ℕ) : Function.Injective (liftLayerBit s) := by
  intro x y h
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl
  · rfl
  · rw [map_zero, liftLayerBit_one] at h
    exact (layerScalar_ne_zero s h.symm).elim
  · rw [map_zero, liftLayerBit_one] at h
    exact (layerScalar_ne_zero s h).elim
  · rfl

@[simp] theorem reduceLevel_liftLayerBit (s : ℕ) (x : ZMod 2) :
    reduceLevel s (s + 1) (Nat.le_succ s) (liftLayerBit s x) = 0 := by
  change reduceLevel s (s + 1) (Nat.le_succ s) ((2 ^ (s + 1) * x.val : ℕ) : Coeff (s + 1)) = 0
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_right _ _

private theorem exists_liftLayerBit (s : ℕ) (x : Coeff (s + 1))
    (h : reduceLevel s (s + 1) (Nat.le_succ s) x = 0) : ∃ b, liftLayerBit s b = x := by
  let r := reduceLevel s (s + 1) (Nat.le_succ s)
  have hv : (x.val : Coeff s) = 0 := by
    rw [← map_natCast r, ZMod.natCast_zmod_val]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hv
  have hlt := x.val_lt
  rw [hk, pow_succ (2 : ℕ) (s + 1)] at hlt
  have hk₂ : k < 2 := Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨(k : ZMod 2), ?_⟩
  change ((2 ^ (s + 1) * (k : ZMod 2).val : ℕ) : Coeff (s + 1)) = x
  rw [ZMod.val_natCast_of_lt hk₂, ← hk, ZMod.natCast_zmod_val]

variable {I : Type*} [Fintype I]

/-- The binary trace-zero matrix space, as a subspace of square
matrices. -/
abbrev TraceZero (I : Type*) [Fintype I] :=
  (Matrix.traceLinearMap (n := I) (R := ZMod 2) (ZMod 2)).ker

theorem finrank_traceZero [DecidableEq I] [Nonempty I] :
    Module.finrank (ZMod 2) (TraceZero I) = Fintype.card I ^ 2 - 1 := by
  let tr := Matrix.traceLinearMap (n := I) (R := ZMod 2) (ZMod 2)
  have hs : Function.Surjective tr := by
    let i : I := Classical.choice inferInstance
    intro r
    exact ⟨Matrix.single i i r, Matrix.trace_single_eq_same i r⟩
  have h := tr.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Module.finrank_self, mul_one] at h
  change 1 + Module.finrank (ZMod 2) (TraceZero I) = Fintype.card I * Fintype.card I at h
  rw [pow_two]
  omega

/-- Apply the inclusion of the high digit entrywise. -/
def scaledBitMatrix (s : ℕ) (X : Matrix I I (ZMod 2)) : Matrix I I (Coeff (s + 1)) :=
  X.map (liftLayerBit s)

omit [Fintype I] in
private theorem scaledBitMatrix_eq_smul (s : ℕ) (X : Matrix I I (ZMod 2)) :
    scaledBitMatrix s X = layerScalar s • X.map (fun x => (x.val : Coeff (s + 1))) := by
  apply Matrix.ext
  intro i j
  change ((2 ^ (s + 1) * (X i j).val : ℕ) : Coeff (s + 1)) =
    ((2 ^ (s + 1) : ℕ) : Coeff (s + 1)) * ((X i j).val : Coeff (s + 1))
  exact Nat.cast_mul _ _

private theorem trace_scaledBitMatrix (s : ℕ) (X : Matrix I I (ZMod 2)) :
    (scaledBitMatrix s X).trace = liftLayerBit s X.trace := by
  change (∑ i, liftLayerBit s (X i i)) = liftLayerBit s (∑ i, X i i)
  rw [map_sum]

variable [DecidableEq I]

/-- The exact determinant of a first-order lift is one plus its
scaled trace. -/
theorem det_one_add_layer (s : ℕ) (X : Matrix I I (ZMod 2)) :
    (1 + scaledBitMatrix s X).det = 1 + liftLayerBit s X.trace := by
  let A := X.map fun x => (x.val : Coeff (s + 1))
  have hA : scaledBitMatrix s X = layerScalar s • A := scaledBitMatrix_eq_smul s X
  rw [hA, Matrix.det_one_add_smul, layerScalar_sq, mul_zero, add_zero]
  rw [mul_comm A.trace, ← smul_eq_mul, ← Matrix.trace_smul, ← hA, trace_scaledBitMatrix]

omit [Fintype I] [DecidableEq I] in
private theorem scaledBitMatrix_add (s : ℕ) (X Y : Matrix I I (ZMod 2)) :
    scaledBitMatrix s (X + Y) = scaledBitMatrix s X + scaledBitMatrix s Y :=
  Matrix.ext fun i j => map_add (liftLayerBit s) (X i j) (Y i j)

omit [DecidableEq I] in
private theorem scaledBitMatrix_mul_zero (s : ℕ) (X Y : Matrix I I (ZMod 2)) :
    scaledBitMatrix s X * scaledBitMatrix s Y = 0 := by
  rw [scaledBitMatrix_eq_smul, scaledBitMatrix_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← pow_two, layerScalar_sq, zero_smul]

/-- The kernel of reduction between two consecutive levels. -/
abbrev Layer (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :=
  ↥(reduceGroup (I := I) s (s + 1) (Nat.le_succ s)).ker

private def layerOfTraceZero (s : ℕ) (X : TraceZero I) : Layer I s := by
  let r := reduceLevel s (s + 1) (Nat.le_succ s)
  let A := 1 + scaledBitMatrix s X.1
  have ht : X.1.trace = 0 := X.2
  have hdet : A.det = 1 := by
    change (1 + scaledBitMatrix s X.1).det = 1
    rw [det_one_add_layer, ht, map_zero, add_zero]
  have hr : r.mapMatrix A = 1 := by
    change r.mapMatrix (1 + scaledBitMatrix s X.1) = 1
    rw [map_add, map_one]
    exact add_eq_left.mpr (Matrix.ext fun i j => reduceLevel_liftLayerBit s (X.1 i j))
  have hseed : (reduce (s + 1)).mapMatrix A = 1 := calc
    _ = (reduce s).mapMatrix (r.mapMatrix A) :=
      Matrix.ext fun i j => (reduce_reduceLevel s (s + 1) (Nat.le_succ s) (A i j)).symm
    _ = _ := by rw [hr, map_one]
  refine ⟨⟨⟨A, hdet⟩, (mem_seed_iff _).mpr hseed⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hr)

private def traceLayerMap (s : ℕ) : Multiplicative (TraceZero I) →* Layer I s where
  toFun X := layerOfTraceZero s X.toAdd
  map_one' := Subtype.ext (Subtype.ext (Subtype.ext (by
    change 1 + scaledBitMatrix s (0 : Matrix I I (ZMod 2)) = 1
    exact add_eq_left.mpr (Matrix.ext fun _ _ => map_zero (liftLayerBit s)))))
  map_mul' X Y := Subtype.ext (Subtype.ext (Subtype.ext (by
    change 1 + scaledBitMatrix s (X.toAdd.1 + Y.toAdd.1) =
      (1 + scaledBitMatrix s X.toAdd.1) * (1 + scaledBitMatrix s Y.toAdd.1)
    simp only [scaledBitMatrix_add, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      scaledBitMatrix_mul_zero, add_zero, add_assoc])))

private theorem traceLayerMap_injective (s : ℕ) : Function.Injective (traceLayerMap (I := I) s) := by
  intro X Y h
  have hm := congrArg (fun g : Layer I s => g.1.1.1) h
  change 1 + scaledBitMatrix s X.toAdd.1 = 1 + scaledBitMatrix s Y.toAdd.1 at hm
  have hs := add_left_cancel hm
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact liftLayerBit_injective s (congr_fun (congr_fun hs i) j)

private theorem traceLayerMap_surjective (s : ℕ) : Function.Surjective (traceLayerMap (I := I) s) := by
  intro g
  let r := reduceLevel s (s + 1) (Nat.le_succ s)
  let A : Matrix I I (Coeff (s + 1)) := g.1.1.1
  have hred : r.mapMatrix A = 1 := congrArg (fun x : Group I s => x.1.1) g.2
  have hz : r.mapMatrix (A - 1) = 0 := by rw [map_sub, hred, map_one, sub_self]
  have he (i j : I) : ∃ b : ZMod 2, liftLayerBit s b = (A - 1) i j :=
    exists_liftLayerBit s _ (congr_fun (congr_fun hz i) j)
  choose x hx using he
  let X : Matrix I I (ZMod 2) := Matrix.of x
  have hX : scaledBitMatrix s X = A - 1 := Matrix.ext hx
  have hA : 1 + scaledBitMatrix s X = A := by rw [hX, add_comm 1, sub_add_cancel]
  have hd := det_one_add_layer s X
  rw [hA, show A.det = 1 from g.1.1.2] at hd
  have ht : X.trace = 0 := liftLayerBit_injective s ((add_eq_left.mp hd.symm).trans (map_zero _).symm)
  exact ⟨Multiplicative.ofAdd ⟨X, ht⟩, Subtype.ext (Subtype.ext (Subtype.ext hA))⟩

/-- The actual adjacent reduction kernel is the additive group of
trace-zero binary matrices. -/
noncomputable def traceZeroLayerEquiv (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    Multiplicative (TraceZero I) ≃* (reduceGroup (I := I) s (s + 1) (Nat.le_succ s)).ker :=
  MulEquiv.ofBijective (traceLayerMap s) ⟨traceLayerMap_injective s, traceLayerMap_surjective s⟩

/-- Reducing a filtration subgroup to its first nonzero digit gives
a homomorphism onto the adjacent layer. -/
def filtrationStepMap (t s : ℕ) (h : s < t) : filtration I t s →* Layer I s where
  toFun g := ⟨reduceGroup (s + 1) t h g.1, by
    have hg : g.1 ∈ (reduceGroup s t h.le).ker :=
      (congrArg (fun K : Subgroup (Group I t) => g.1 ∈ K) (filtration_eq_ker h.le)).mp g.2
    exact (reduceGroup_apply_trans s (s + 1) t (Nat.le_succ s) h g.1).trans hg⟩
  map_one' := Subtype.ext (map_one (reduceGroup (s + 1) t h))
  map_mul' g k := Subtype.ext (map_mul (reduceGroup (s + 1) t h) g.1 k.1)

theorem filtrationStepMap_ker (t s : ℕ) (h : s < t) (g : filtration I t s) :
    g ∈ (filtrationStepMap t s h).ker ↔ g.1 ∈ filtration I t (s + 1) := by
  rw [filtration_eq_ker h]
  exact ⟨fun hg => congrArg (fun x : Layer I s => x.1) hg, fun hg => Subtype.ext hg⟩

theorem filtrationStepMap_surjective [Nonempty I] (t s : ℕ) (h : s < t) :
    Function.Surjective (filtrationStepMap (I := I) t s h) := by
  intro g
  obtain ⟨k, hk⟩ := reduceGroup_surjective (I := I) (s + 1) t h g.1
  have hmem : k ∈ filtration I t s := by
    rw [filtration, dif_pos h.le]
    change reduceGroup s t h.le k = 1
    rw [← reduceGroup_apply_trans s (s + 1) t (Nat.le_succ s) h, hk]
    exact g.2
  exact ⟨⟨k, hmem⟩, Subtype.ext hk⟩

/-- Successive quotients of the congruence filtration are the
additive trace-zero matrix spaces. -/
noncomputable def filtrationQuotientEquiv (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (t s : ℕ) (h : s < t) :
    (filtration I t s ⧸ (filtrationStepMap (I := I) t s h).ker) ≃* Multiplicative (TraceZero I) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (filtrationStepMap_surjective t s h)).trans
    (traceZeroLayerEquiv I s).symm

end QLDPCEncoding.CongruenceSeed
