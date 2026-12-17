import QLDPCEncoding.InterpolationMatrix
import QLDPCEncoding.RowCombine
import QLDPCEncoding.ResidualCircuit

/-! Assembly of both child tables for a group of rows. -/
namespace QLDPCEncoding.AdditiveFFT
noncomputable section

variable {T W R U : Type} [DecidableEq T] [DecidableEq W] [DecidableEq R]
  [Fintype U] [DecidableEq U] [Fintype R]

structure RowOrders (U R : Type) [Fintype U] [Fintype R] where
  vars : Fin (Fintype.card U) ≃ U
  rows : Fin (Fintype.card R) ≃ R

def across (U : Type) (C : Bits T →ₗ[Bit] Bits R) :
    Bits (Finset U × T) →ₗ[Bit] Bits (R × Finset U) where
  toFun v p := C (fun i => v (p.2,i)) p.1
  map_add' x y := by
    funext p
    exact congrFun (C.map_add (fun i => x (p.2,i)) (fun i => y (p.2,i))) p.1
  map_smul' c x := by
    funext p
    exact congrFun (C.map_smul c (fun i => x (p.2,i))) p.1

def acrossRows (vars : Fin (Fintype.card U) ≃ U)
    (kernel : List (List (CNOT (AdditionWires T R W)))) :=
  let Y := Finset U
  let f := (Equiv.prodSumDistrib Y T (R ⊕ W)).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib Y R W))
  let g := (Equiv.refl (Y × T)).sumCongr
    ((Equiv.prodComm Y R).sumCongr (Equiv.refl (Y × W)))
  CNOT.embedLayers g.toEmbedding
    (CNOT.embedLayers f.toEmbedding (CNOT.parallelOn (subsets vars) kernel))

omit [Fintype R] in
theorem acrossCircuit (vars : Fin (Fintype.card U) ≃ U) (C : Bits T →ₗ[Bit] Bits R) (D : CleanAddition C W) :
    ∃ A : CleanAddition (across U C) (Finset U × W),
      A.layers = acrossRows vars D.layers ∧ A.layers.length = D.layers.length ∧
      A.layers.flatten.length = 2 ^ Fintype.card U * D.layers.flatten.length := by
  let e := Equiv.refl (Finset U × T)
  let g := Equiv.prodComm (Finset U) R
  obtain ⟨hn,ha,hl⟩ := subsets_spec vars
  let xs := subsets vars
  refine ⟨(D.parallelOn xs hn ha).reindex e g,rfl,?_⟩
  obtain ⟨h,h'⟩ := (D.parallelOn xs hn ha).reindex_resources e g
  obtain ⟨hp,hp'⟩ := CleanAddition.parallelOn_resources xs hn ha D
  rw [h,h',hp,hp',show xs.length = _ from hl]
  exact ⟨rfl,rfl⟩

def subtable (f : Finset U → Bits T) : Bits (Finset U × T) :=
  fun p => (∑ S ∈ p.1.powerset, f S) p.2

def reducedTable (a : R → U) (f : Finset U → Bits R) : Bits (Residual a) :=
  fun p => ∑ S ∈ p.val.2.powerset, f S p.val.1

def parentTable (f : Finset U → Bits R) : Bits (R × Finset U) :=
  fun p => ∑ S ∈ p.2.powerset, f S p.1

def execute {C : Bits T →ₗ[Bit] Bits R} (A : CleanAddition C W)
    (x : Bits T) (y : Bits R) :=
  CNOT.run A.layers.flatten (additionWord x y 0)

/-- Both additions target the same parent. The first clears all its
field arrays before the two residual layers. The maps and schedules
are fixed independently of the parent polynomial and target data. -/
theorem assemble [Fintype T] (ord : RowOrders U R) (a : R → U) (C : Bits T →ₗ[Bit] Bits R)
    (D : CleanAddition C W) (r : ℕ) (cols : Fin (Fintype.card T) ≃ T)
    (hC : ∀ S : Finset U, S.card ≤ r → ∀ x : Bits R,
      ∃ y, ∀ i, a i ∈ S → C y i = x i) :
    ∃ (P : Finset U → Bits R →ₗ[Bit] Bits T)
      (A : CleanAddition (across U C) (Finset U × W))
      (B : CleanAddition (LinearMap.funLeft Bit Bit (strip a)) Empty),
      A.layers = acrossRows ord.vars D.layers ∧
      B.layers = residualRows a ord.vars ord.rows ∧
      A.layers.length + B.layers.length = D.layers.length + 2 ∧
      A.layers.flatten.length + B.layers.flatten.length =
        2 ^ Fintype.card U * (D.layers.flatten.length + Fintype.card R) ∧
      (∀ S : Finset U, S.card ≤ r → P S = sharedMap a C
        ord.rows cols S) ∧
      (∀ S : Finset U, S.card ≤ r → ∀ x i, a i ∈ S → C (P S x) i = x i) ∧
      ∀ f : Finset U → Bits R, (∀ S, r < S.card → f S = 0) →
        let shared := fun S => P S (f S)
        let rem := fun S => f S + C (shared S)
        (∀ S, r < S.card → shared S = 0 ∧ rem S = 0) ∧
        (∀ S i, a i ∈ S → rem S i = 0) ∧
        ∀ y : Bits (R × Finset U), ∃ z : Bits (R × Finset U),
          execute A (subtable shared) y =
            additionWord (subtable shared) z 0 ∧
          CNOT.run B.layers.flatten (additionWord (reducedTable a rem) z 0) =
            additionWord (reducedTable a rem) (y + parentTable f) 0 := by
  obtain ⟨P,hOrder,hP⟩ := rowSplit a C r hC ord.rows cols
  obtain ⟨A,la,da,ga⟩ := acrossCircuit (U := U) ord.vars C D
  obtain ⟨B,lb,db,gb⟩ := residualCircuit a ord.vars ord.rows
  refine ⟨P,A,B,la,lb,by rw [da,db],by rw [ga,gb]; ring,hOrder,?_,?_⟩
  · intro S hs x i hi
    let f : Finset U → Bits R := fun V => if V = S then x else 0
    have hf (V : Finset U) (h : r < V.card) : f V = 0 := by
      have hn : V ≠ S := by rintro rfl; omega
      simp [f,hn]
    have hz := (hP f hf).2.1 S i hi
    change f S i + C (P S (f S)) i = 0 at hz
    simp only [f,if_true] at hz
    exact add_left_cancel (hz.trans (binary_add_self (x i)).symm)
  intro f hf shared rem
  obtain ⟨hz,ho,he⟩ := hP f hf
  refine ⟨hz,ho,fun y => ⟨_,A.run _ _,?_⟩⟩
  rw [B.run,add_assoc]
  congr 2
  funext p
  exact (he p.2 p.1).symm

structure GroupImage (R T W : Type) [Fintype R] [Fintype T] where
  data : LocalMatrix R T
  kernel : List (List (CNOT (AdditionWires T R W)))
  width : ℕ
  wires : Fin width ≃ W

def GroupReturn (ord : RowOrders U R) (a : R → U) (T W : Type)
    [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    (r slots work depth size : ℕ) (src : GroupImage R T W) : Prop :=
    ∃ (M : LocalMatrix R T) (C : Bits T →ₗ[Bit] Bits R)
      (P : Finset U → Bits R →ₗ[Bit] Bits T)
      (A : CleanAddition (across U C) (Finset U × W))
      (D : CleanAddition (LinearMap.funLeft Bit Bit (strip a)) Empty),
      M = src.data ∧
      A.layers = acrossRows ord.vars src.kernel ∧
      D.layers = residualRows a ord.vars ord.rows ∧
      M.table.value = Suffix.orderedMatrix ord.rows M.cols C ∧
      M.table.work ≤ matrixSweep (Fintype.card T) (Fintype.card W) depth (Fintype.card R) ∧
      Fintype.card T ≤ slots ∧
      Fintype.card (Finset U × W) = work ∧
      A.layers.length + D.layers.length = depth ∧
      A.layers.flatten.length + D.layers.flatten.length ≤
        size ∧
      (∀ S : Finset U, S.card ≤ r → P S = sharedMap a C
        ord.rows M.cols S) ∧
      (∀ S : Finset U, S.card ≤ r → ∀ x i, a i ∈ S → C (P S x) i = x i) ∧
      ∀ f : Finset U → Bits R, (∀ S, r < S.card → f S = 0) →
        let shared := fun S => P S (f S)
        let rem := fun S => f S + C (shared S)
        (∀ S, r < S.card → shared S = 0 ∧ rem S = 0) ∧
        (∀ S i, a i ∈ S → rem S i = 0) ∧
        ∀ y : Bits (R × Finset U), ∃ z : Bits (R × Finset U),
          execute A (subtable shared) y =
            additionWord (subtable shared) z 0 ∧
          CNOT.run D.layers.flatten (additionWord (reducedTable a rem) z 0) =
            additionWord (reducedTable a rem) (y + parentTable f) 0

/-- Physical cost of one complete group combine. The field dimension,
row padding and interpolation order remain visible in the bound. -/
theorem groupReturn {K I B : Type} [Field K] [CharP K 2] [Algebra Bit K]
    [Fintype K] [AddCommGroup I] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] (e : K ≃ₗ[Bit] Bits I)
    (hc : Fintype.card K = 2 ^ Fintype.card I)
    {l : List K} (p : Path l ≃ K) (point : U ↪ Path l)
    (L : List (List (CNOT (ArrayWire B l I))))
    (ord : RowOrders U R) (row : R ↪ U × B × I) (r : ℕ) (program : IsFieldProgram e p L)
    (cols : Fin (Fintype.card (Slot B l r I)) ≃ Slot B l r I)
    (order : Fin (Fintype.card (ArrayWire B l I)) ≃ ArrayWire B l I) :
    let s := Fintype.card I
    let b := Fintype.card B
    let v := Fintype.card R
    let q := 2 ^ Fintype.card U
    let a := fun i => (row i).1
    GroupReturn ord a (Slot B l r I) (ArrayWire B l I) r (b*(r*s)) (q*(b*2^s*s))
        (2*(s*(s+1)) + 5) (q * (2*(s*(s+1)*(b*2^s*s)) + 2*(b*(r*s)) + 2*v))
        ⟨⟨cols,interpolationMatrix order ord.rows cols row point L⟩,
          combineLayers row l point r ord.rows cols L,_,order⟩ := by
  intro s b v q a
  have hC := rowCircuit row e hc p point L program
  obtain ⟨hl,hv,hd,hg,_⟩ := program
  obtain ⟨E,eqE,de,ge⟩ := combineCircuit row l point r ord.rows cols L hv
  obtain ⟨P,A,D,la,ld,hdepth,hgates,hOrder,hP,hrun⟩ :=
    assemble ord a (rowMap row l point L r) E r cols (hC r)
  have ht := slotBound (B := B) (I := I) l r
  unfold GroupReturn
  let M : LocalMatrix R (Slot B l r I) :=
    ⟨cols,interpolationMatrix order ord.rows cols row point L⟩
  refine ⟨M,rowMap row l point L r,P,A,D,rfl,by rw [la,eqE],ld,interpolationMatrix_eq _ _ _ _ _ _,?_,
    ht,?_,?_,?_,hOrder,hP,hrun⟩
  · apply (interpolationMatrix_work order ord.rows cols row point L).trans
    have hcW : Fintype.card (ArrayWire B l I) = b*2^s*s := by
      have hp : Fintype.card (Path l) = 2^s := by rw [← Nat.card_eq_fintype_card,pathCard,hl]
      simp only [ArrayWire,Fintype.card_prod,hp,b,s,mul_assoc]
    unfold matrixSweep
    rw [hcW]
    have hgl := hg.trans (Nat.mul_le_mul_right (b*2^s*s)
      (show s*(s+1) ≤ 2*(s*(s+1))+5 by omega))
    gcongr
  · have hpath : Fintype.card (Path l) = 2 ^ s := by
      rw [← Nat.card_eq_fintype_card,pathCard,hl]
    simp only [ArrayWire,Fintype.card_prod,Fintype.card_finset,hpath,q,b,s,mul_assoc]
  · rw [hdepth,de,hd]
  · rw [hgates,ge]
    apply Nat.mul_le_mul_left
    unfold b s v
    omega

end
end QLDPCEncoding.AdditiveFFT
