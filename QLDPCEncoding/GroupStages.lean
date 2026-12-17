import QLDPCEncoding.RowGroup
import QLDPCEncoding.SuffixBatch

/-! Physical stages of a recursive row split. Both coefficient generation
and table recombination use the same linear sections. -/
namespace QLDPCEncoding.AdditiveFFT
noncomputable section
variable {R U T W : Type} [Fintype U] [DecidableEq U]
  [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  [Fintype W] [DecidableEq W]

abbrev ChildTables (a : R → U) (T : Type) := (Finset U × T) ⊕ Residual a

def rejoin (a : R → U) (C : Bits T →ₗ[Bit] Bits R) :
    Bits (ChildTables a T) →ₗ[Bit] Bits (R × Finset U) :=
  (across U C).comp (LinearMap.funLeft Bit Bit Sum.inl) +
    (LinearMap.funLeft Bit Bit (strip a)).comp (LinearMap.funLeft Bit Bit Sum.inr)

def rows (r : ℕ) (f : Finset U → Bits R) : Bits (Σ _ : Active U r, R) :=
  fun p => f p.1.val p.2

variable {a : R → U} {r slots work depth size : ℕ}

def rejoinRows (ord : RowOrders U R) (a : R → U) (src : GroupImage R T W) :=
  let l : Finset U × T ↪ ChildTables a T := ⟨Sum.inl,Sum.inl_injective⟩
  let g : Residual a ↪ ChildTables a T := ⟨Sum.inr,Sum.inr_injective⟩
  let v : Empty ↪ Finset U × W := ⟨Empty.elim,by intro x; cases x⟩
  let e := Function.Embedding.sumMap l (Function.Embedding.refl ((R × Finset U) ⊕ Finset U × W))
  let f := Function.Embedding.sumMap g (Function.Embedding.sumMap
    (Function.Embedding.refl (R × Finset U)) v)
  CNOT.embedLayers e (acrossRows ord.vars src.kernel) ++
    CNOT.embedLayers f (residualRows a ord.vars ord.rows)

/-- The physical rejoin reads disjoint shared and residual tables.
The two component schedules share their output and scratch addresses. -/
theorem GroupReturn.rejoinCircuit {ord : RowOrders U R} {src : GroupImage R T W}
    (h : GroupReturn ord a T W r slots work depth size src) :
    ∃ (M : LocalMatrix R T) (C : Bits T →ₗ[Bit] Bits R) (P : Finset U → Bits R →ₗ[Bit] Bits T)
      (A : CleanAddition (rejoin a C) (Finset U × W)),
      M = src.data ∧ A.layers = rejoinRows ord a src ∧
      M.table.value = Suffix.orderedMatrix ord.rows M.cols C ∧
      M.table.work ≤ matrixSweep (Fintype.card T) (Fintype.card W) depth (Fintype.card R) ∧
      Fintype.card T ≤ slots ∧ Fintype.card (Finset U × W) = work ∧
      A.layers.length = depth ∧ A.layers.flatten.length ≤ size ∧
      (∀ S : Finset U, S.card ≤ r → P S = sharedMap a C
        ord.rows M.cols S) ∧
      (∀ S : Finset U, S.card ≤ r → ∀ x i, a i ∈ S → C (P S x) i = x i) ∧
      ∀ f : Finset U → Bits R, (∀ S, r < S.card → f S = 0) →
        let shared := fun S => P S (f S)
        let rem := fun S => f S + C (shared S)
        (∀ S, r < S.card → shared S = 0 ∧ rem S = 0) ∧
        (∀ S i, a i ∈ S → rem S i = 0) ∧
        rejoin a C (Sum.elim (subtable shared) (reducedTable a rem)) = parentTable f := by
  obtain ⟨M,C,P,A,D,hm,la,ld,hM,hwM,ht,hw,hd,hg,horder,hP,hf⟩ := h
  let l : Finset U × T ↪ ChildTables a T := ⟨Sum.inl,Sum.inl_injective⟩
  let g : Residual a ↪ ChildTables a T := ⟨Sum.inr,Sum.inr_injective⟩
  let u := Function.Embedding.refl (Finset U × W)
  let v : Empty ↪ Finset U × W := ⟨Empty.elim,by intro x; cases x⟩
  let B := A.onSubregisters l u
  let E := D.onSubregisters g v
  obtain ⟨gb,db⟩ := A.onSubregisters_resources l u
  obtain ⟨ge,de⟩ := D.onSubregisters_resources g v
  obtain ⟨gab,dab⟩ := B.add_resources E
  refine ⟨M,C,P,B.add E,hm,?_,hM,hwM,ht,hw,?_,?_,horder,hP,?_⟩
  · simp only [B,E,CleanAddition.add,CleanAddition.onSubregisters,la,ld]
    unfold rejoinRows
    dsimp only
    congr 2 <;> apply Function.Embedding.ext <;> rintro (i|j|w) <;> rfl
  · rw [dab]; unfold B E; rw [db,de,hd]
  · rw [gab]; unfold B E; rw [gb,ge]; exact hg
  intro f hcap shared rem
  obtain ⟨hz,ho,hs⟩ := hf f hcap
  refine ⟨hz,ho,?_⟩
  obtain ⟨z,ha,hb⟩ := hs 0
  unfold execute at ha
  rw [A.run,zero_add] at ha
  rw [D.run,zero_add] at hb
  have he : across U C (subtable shared) = z := by
    funext j
    exact congrFun ha (.inr (.inl j))
  change across U C (subtable shared) + (reducedTable a rem ∘ strip a) = _
  rw [he]
  funext j
  exact congrFun hb (.inr (.inl j))

set_option maxHeartbeats 1000000 in
/-- Generate all active coefficient lists in parallel. The list of
retained residual positions depends on the suffix. -/
theorem generate (ord : RowOrders U R) (cols : Fin (Fintype.card T) ≃ T) (C : Bits T →ₗ[Bit] Bits R) (P : Finset U → Bits R →ₗ[Bit] Bits T)
    (p : ℕ) (hp : Fintype.card T + Fintype.card R ≤ 2^p)
    (horder : ∀ S : Finset U, S.card ≤ r → P S = sharedMap a C
      ord.rows cols S)
    (hP : ∀ S : Finset U, S.card ≤ r → ∀ x i, a i ∈ S → C (P S x) i = x i) :
    ∃ (F : Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits (Output a T r))
      (A : CleanAddition F (CoeffWork a T r p)),
      A.layers = (Suffix.batch ord.vars r
        ord.rows cols a hp
        (Suffix.orderedMatrix ord.rows cols C)).layers ∧
      A.layers.length = 12*p+12 ∧
      A.layers.flatten.length ≤ Fintype.card (Active U r) * ((12*p+12)*(2^p)^2) ∧
      Fintype.card (CoeffWork a T r p) ≤ Fintype.card (Active U r) * (4*(2^p)^2) ∧
      ∀ (f : Finset U → Bits R) (s : Active U r),
        let v := fun t => F (rows r f) ⟨s,t⟩
        v ∘ Sum.inl = P s.val (f s.val) ∧
        residualValue a s.val v = f s.val + C (P s.val (f s.val)) := by
  let i := ord.rows
  let j := cols
  let out (s : Active U r) := Suffix.childOrder i j a s.val
  have hm : Fintype.card R ≤ 2^p := by omega
  let hk (s : Active U r) := Suffix.childOrder_bound i a s.val hp
  let h (s : Active U r) := Suffix.coefficientCircuit i j a s.val (out s) hm (hk s) C
  let D (s : Active U r) : CleanAddition (childrenMap a s.val C (P s.val))
      (RowMap.LocalWork R (Children (T := T) a s.val) p p) :=
    ⟨_, (h s).1, fun x y => by rw [horder s.val s.property]; exact (h s).2.1 x y⟩
  have hd (s : Active U r) : (D s).layers.length ≤ 12*p+12 :=
    (h s).2.2.1.le.trans (show 6*p+5 ≤ 12*p+12 by omega)
  obtain ⟨hn,ha,_⟩ := Suffix.activeMasks_spec ord.vars r
  obtain ⟨A,he,da,ga⟩ := CleanAddition.orderedTables _ hn ha D (12*p+12) hd
  refine ⟨_,A,he,da,?_,?_,?_⟩
  · rw [ga]
    exact (Finset.sum_le_sum (fun s _ => (h s).2.2.2.1)).trans (by simp)
  · unfold CoeffWork
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun s _ => (h s).2.2.2.2)).trans (by simp)
  · intro f s v
    exact childrenRun a s.val C (P s.val) (hP s.val s.property) (f s.val)

end
end QLDPCEncoding.AdditiveFFT
