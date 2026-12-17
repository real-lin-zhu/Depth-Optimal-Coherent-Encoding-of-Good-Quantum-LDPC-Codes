import QLDPCEncoding.GroupStages

/-! Factorization of the row-group evaluation map into two physical
stages and a smaller collection of ordinary subset evaluations. -/
namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset
variable {R T U W : Type} [DecidableEq U] (a : R → U) (r : ℕ)

/-- Source coordinates of the recursive problems. A residual row
only has coefficients on suffixes that omit its assigned variable. -/
abbrev ChildCoeffs (a : R → U) (T : Type) (r : ℕ) :=
  (Active U r × T) ⊕ {p : Residual a // p.val.2.card ≤ r}

def childLayout : ChildCoeffs a T r ≃ Output a T r where
  toFun := Sum.elim (fun p => ⟨p.1,.inl p.2⟩)
    (fun p => ⟨⟨p.val.val.2,p.property⟩,.inr ⟨p.val.val.1,p.val.property⟩⟩)
  invFun := fun p => Sum.elim (fun t => .inl (p.1,t))
    (fun i => .inr ⟨⟨(i.val,p.1.val),i.property⟩,p.1.property⟩) p.2
  left_inv := by rintro (p|p) <;> rfl
  right_inv := by rintro ⟨s,t|i⟩ <;> rfl

def childEval : Bits (ChildCoeffs a T r) →ₗ[Bit] Bits (ChildTables a T) :=
  LinearMap.pi <| Sum.elim
    (fun p => ∑ S ∈ p.1.powerset,
      if h : S.card ≤ r then LinearMap.proj (.inl (⟨S,h⟩,p.2)) else 0)
    (fun p => ∑ S ∈ p.val.2.powerset,
      if h : S.card ≤ r ∧ a p.val.1 ∉ S then
        LinearMap.proj (.inr ⟨⟨(p.val.1,S),h.2⟩,h.1⟩) else 0)

def expandRows (x : Bits (Σ _ : Active U r, R)) (S : Finset U) : Bits R :=
  if h : S.card ≤ r then fun i => x ⟨⟨S,h⟩,i⟩ else 0

omit [DecidableEq U] in
theorem expandRowsRun (x : Bits (Σ _ : Active U r, R)) :
    rows r (expandRows r x) = x := by
  funext p
  simp [rows,expandRows,p.1.property]

def evaluateRows : Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits (R × Finset U) where
  toFun x := parentTable (expandRows r x)
  map_add' x y := by
    funext p
    rw [Pi.add_apply,parentTable,parentTable,parentTable,← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    unfold expandRows
    split <;> simp
  map_smul' c x := by
    funext p
    simp only [parentTable,RingHom.id_apply,Pi.smul_apply,smul_sum]
    apply sum_congr rfl
    intro S _
    unfold expandRows
    split <;> simp

/-- The recursive call sees exactly the shared and residual coefficient
lists produced by the parallel physical stage. -/
theorem evalChildren (v : Bits (Output a T r)) (g : Finset U → Bits T)
    (z : Finset U → Bits R)
    (hz : ∀ S, r < S.card → g S = 0 ∧ z S = 0)
    (he : ∀ s : Active U r,
      let u := fun t => v ⟨s,t⟩
      u ∘ Sum.inl = g s.val ∧ residualValue a s.val u = z s.val) :
    childEval a r (v ∘ childLayout a r) =
      Sum.elim (subtable g) (reducedTable a z) := by
  funext p
  cases p with
  | inl p =>
    simp only [childEval,LinearMap.pi_apply,Sum.elim_inl,LinearMap.sum_apply,subtable,
      Finset.sum_apply]
    apply sum_congr rfl
    intro S _
    by_cases h : S.card ≤ r
    · rw [dif_pos h]
      exact congrFun (he ⟨S,h⟩).1 p.2
    · rw [dif_neg h,(hz S (lt_of_not_ge h)).1]; rfl
  | inr p =>
    simp only [childEval,LinearMap.pi_apply,Sum.elim_inr,LinearMap.sum_apply,reducedTable]
    apply sum_congr rfl
    intro S hs
    have hn : a p.val.1 ∉ S := fun h => p.property (mem_powerset.mp hs h)
    by_cases h : S.card ≤ r
    · rw [dif_pos ⟨h,hn⟩]
      have ht := congrFun (he ⟨S,h⟩).2 p.val.1
      simp only [residualValue,dif_pos hn] at ht
      exact ht
    · rw [dif_neg (fun hh => h hh.1),(hz S (lt_of_not_ge h)).2]; rfl

variable [Fintype U] [Fintype R] [DecidableEq R]
  [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  {a r} {slots work depth size : ℕ}

/-- Retain the ordered matrix used to compile the actual descent layers.
The matrix is shared by all masks of the group. -/
structure BatchSource (U R T : Type) [Fintype U] [Fintype R] [Fintype T] (p : ℕ) where
  fits : Fintype.card T + Fintype.card R ≤ 2^p
  ord : RowOrders U R
  data : LocalMatrix R T

def BatchSource.matrix {p : ℕ} (b : BatchSource U R T p) := b.data.table.value

def BatchSource.layers {p : ℕ} (b : BatchSource U R T p) (a : R → U) (r : ℕ) :=
  let B := Suffix.batch b.ord.vars r b.ord.rows
    b.data.cols a b.fits b.matrix
  let e := (Equiv.refl (Σ _ : Active U r, R)).sumCongr
    ((childLayout (T := T) a r).symm.sumCongr (Equiv.refl (CoeffWork a T r p)))
  CNOT.embedLayers e.toEmbedding B.layers

/-- The shared and residual stages of a group factor the original map.
The intermediate evaluation is expressed on the actual child wires. -/
theorem GroupReturn.factor {ord : RowOrders U R} {src : GroupImage R T W}
    (h : GroupReturn ord a T W r slots work depth size src)
    (p : ℕ) (hp : slots + Fintype.card R ≤ 2^p) :
    ∃ (F : Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits (ChildCoeffs a T r))
      (G : Bits (ChildTables a T) →ₗ[Bit] Bits (R × Finset U))
      (A : CleanAddition F (CoeffWork a T r p))
      (B : CleanAddition G (Finset U × W)),
      B.layers = rejoinRows ord a src ∧
      (∃ b : BatchSource U R T p, b.ord = ord ∧ b.data = src.data ∧ A.layers = b.layers a r ∧
        b.data.table.work ≤ matrixSweep (Fintype.card T) (Fintype.card W) depth (Fintype.card R)) ∧
      G.comp ((childEval a r).comp F) = evaluateRows r ∧
      A.layers.length = 12*p+12 ∧
      A.layers.flatten.length ≤ Fintype.card (Active U r) * ((12*p+12)*(2^p)^2) ∧
      Fintype.card (CoeffWork a T r p) ≤ Fintype.card (Active U r) * (4*(2^p)^2) ∧
      B.layers.length = depth ∧ B.layers.flatten.length ≤ size ∧
      Fintype.card (Finset U × W) = work ∧
      2 * Fintype.card (ChildTables a T) ≤
        2 ^ Fintype.card U * (2 * slots + Fintype.card R) := by
  obtain ⟨M,C,P,B,hm,lb,hM,hwM,ht,hw,db,gb,horder,hP,hf⟩ := h.rejoinCircuit
  obtain ⟨F,A,hb,da,ga,wa,ha⟩ := generate ord M.cols C P p (by omega) horder hP
  let i := Equiv.refl (Σ _ : Active U r, R)
  let j := (childLayout (T := T) a r).symm
  obtain ⟨g,d⟩ := A.reindex_resources i j
  refine ⟨_,_,A.reindex i j,B,lb,?_,?_,d.trans da,g.le.trans ga,wa,db,gb,hw,?_⟩
  · refine ⟨⟨(Nat.add_le_add_right ht _).trans hp,ord,M⟩,rfl,hm,?_,hwM⟩
    unfold CleanAddition.reindex
    dsimp only
    rw [hb]
    unfold BatchSource.layers BatchSource.matrix
    dsimp only
    rw [hM]
  · apply LinearMap.ext
    intro x
    let f := expandRows r x
    have hcap (S : Finset U) (hs : r < S.card) : f S = 0 := by
      simp [f,expandRows,not_le.mpr hs]
    obtain ⟨hz,_,hr⟩ := hf f hcap
    change rejoin a C (childEval a r (F x ∘ childLayout a r)) = parentTable f
    have he := ha f
    rw [show rows r f = x from expandRowsRun r x] at he
    rw [evalChildren a r (F x) _ _ hz he]
    exact hr
  · unfold ChildTables
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_finset,
      mul_add,volumeResidual,mul_add,mul_comm (Fintype.card R)]
    exact Nat.add_le_add_right (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)) _

end
end QLDPCEncoding.AdditiveFFT
