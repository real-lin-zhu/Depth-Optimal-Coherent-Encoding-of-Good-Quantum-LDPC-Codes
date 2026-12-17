import QLDPCEncoding.RecursiveChildren
import QLDPCEncoding.TailBatches
import QLDPCEncoding.PathOrder
import Mathlib.Data.Nat.Log

namespace QLDPCEncoding.AdditiveFFT
section

structure Index where
  carrier : Type
  [finite : Fintype carrier]
  [dec : DecidableEq carrier]

attribute [instance] Index.finite Index.dec

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]

def symbols (u v s : ℕ) := (v-1)/(u*s) + 1

def sharedSize (u v r : ℕ) :=
  let s := Nat.clog 2 u
  symbols u v s * (min r (2^s) * s)

theorem symbolBounds (u v s : ℕ) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) :
    v ≤ u*(symbols u v s*s) ∧ u*s*symbols u v s ≤ v + u*s := by
  have h₁ := Nat.div_add_mod (v-1) (u*s)
  have h₂ := Nat.mod_lt (v-1) (show 0 < u*s by positivity)
  rw [show u*(symbols u v s*s) = u*s*symbols u v s by ring]
  unfold symbols
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem fieldSize (u : ℕ) (hu : 1 < u) :
    0 < Nat.clog 2 u ∧ u ≤ 2 ^ Nat.clog 2 u ∧ 2 ^ Nat.clog 2 u ≤ 2*u := by
  have hs := Nat.clog_pos (by decide : 1 < 2) hu
  refine ⟨hs,Nat.le_pow_clog (by decide) _,?_⟩
  have h := Nat.pow_lt_of_lt_clog (show Nat.clog 2 u - 1 < Nat.clog 2 u by omega)
  have he : 2 ^ Nat.clog 2 u = 2 ^ (Nat.clog 2 u - 1) * 2 := by
    rw [← pow_succ,Nat.sub_add_cancel hs]
  omega

structure GroupInstance (U R : Type) [Fintype R] where
  assign : R → U
  slots : Index
  workspace : Index
  source : GroupImage R slots.carrier workspace.carrier

def orderedInstance {U R T W : Type} [Fintype R] {c d : ℕ} (cols : Fin c ≃ T)
    (order : Fin d ≃ W) (make : ∀ [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W],
      GroupInstance U R) : GroupInstance U R :=
  @make (Fintype.ofEquiv _ cols) (Function.Injective.decidableEq cols.symm.injective)
    (Fintype.ofEquiv _ order) (Function.Injective.decidableEq order.symm.injective)

theorem orderedInstance_eq {U R T W : Type} [Fintype R] [Fintype T] [DecidableEq T]
    [Fintype W] [DecidableEq W] {c d : ℕ} (cols : Fin c ≃ T) (order : Fin d ≃ W)
    (make : ∀ [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W], GroupInstance U R) :
    orderedInstance cols order make = make := by
  unfold orderedInstance
  congr 1 <;> apply Subsingleton.elim

def sampledImage {T R W : Type} [Fintype T] [Fintype R] {d : ℕ}
    (order : Fin d ≃ W) (rows : Fin (Fintype.card R) ≃ R) (cols : Fin (Fintype.card T) ≃ T)
    (src : T ↪ W) (dst : R ↪ W) (L : List (List (CNOT W))) : GroupImage R T W :=
  let f : GatePlacement T T (AdditionWires T R W) :=
    ⟨⟨Sum.inl,Sum.inl_injective⟩,⟨fun x => .inr (.inr (src x)),by
      intro x y e; exact src.injective (Sum.inr.inj (Sum.inr.inj e))⟩,fun _ _ => Sum.inl_ne_inr⟩
  let g : GatePlacement R R (AdditionWires T R W) :=
    ⟨⟨fun x => .inr (.inr (dst x)),by
      intro x y e; exact dst.injective (Sum.inr.inj (Sum.inr.inj e))⟩,
      ⟨fun x => .inr (.inl x),by intro x y e; simpa using e⟩,
      fun _ _ e => Sum.inr_ne_inl (Sum.inr.inj e)⟩
  let a : W ↪ AdditionWires T R W := ⟨fun x => .inr (.inr x),by intro x y e; simpa using e⟩
  let put := localCopy f (sites cols)
  let get := localCopy g (sites rows)
  ⟨⟨cols,CNOT.circuitColumns order (src ∘ cols) (dst ∘ rows) L.flatten⟩,
    [put] ++ CNOT.embedLayers a L ++ [get] ++ CNOT.embedLayers a (CNOT.reverseLayers L) ++ [put],d,order⟩

/-- Compute both the interpolation table and the layers that sample the
field transform using the same padded row addresses. -/
def fieldInstance {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (ord : RowOrders U R) (r : ℕ) (hu : 1 < Fintype.card U) (hv : 0 < Fintype.card R) :
    GroupInstance U R := by
  let u := Fintype.card U
  let v := Fintype.card R
  let s := Nat.clog 2 u
  let b := symbols u v s
  have hs := (fieldSize u hu).1
  have hq := (fieldSize u hu).2.1
  let : NeZero s := ⟨hs.ne'⟩
  let vars := ord.vars
  let rows := ord.rows
  let point := BinaryField.nodePath vars hq
  let row : R ↪ U × Fin b × Fin s := BinaryField.rowAddress vars rows
    (symbolBounds u v s (by omega) hv hs).1
  let slots := BinaryField.slotOrder (BinaryField.standard s) r b
  let wires := BinaryField.arrayOrder (BinaryField.standard s) b
  exact orderedInstance slots wires @fun _ _ _ _ =>
    let cols := cardOrder slots
    let order := cardOrder wires
    let L := BinaryField.fieldLayers s b
    ⟨fun i => (row i).1,⟨Slot (Fin b) (BinaryField.fieldList (BinaryField.standard s)) r (Fin s)⟩,
      ⟨ArrayWire (Fin b) (BinaryField.fieldList (BinaryField.standard s)) (Fin s)⟩,
      sampledImage order ord.rows cols
        ⟨fun a => (a.1,a.2.1.val,a.2.2),by
          rintro ⟨b,p,i⟩ ⟨c,q,j⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl,h,rfl⟩ := h
          rw [Subtype.ext h]⟩
        ⟨fun i => ((row i).2.1,point (row i).1,(row i).2.2),by
          intro i j h
          simp only [Prod.mk.injEq] at h
          exact row.injective (Prod.ext (point.injective h.2.1) (Prod.ext h.1 h.2.2))⟩ L⟩

/-- Construct the field, a binary coordinate basis and a row injection.
Only the variable and row counts determine the padding. -/
theorem paddedGroup (U R : Type) [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (ord : RowOrders U R) (r : ℕ) (hu : 1 < Fintype.card U) (hv : 0 < Fintype.card R) :
    let u := Fintype.card U
    let v := Fintype.card R
    let s := Nat.clog 2 u
    let b := symbols u v s
    let q := 2 ^ u
    ∃ (a : R → U) (T W : Index) (src : GroupImage R T.carrier W.carrier),
      GroupInstance.mk a T W src = fieldInstance ord r hu hv ∧
      Fintype.card T.carrier = sharedSize u v r ∧
      GroupReturn ord a T.carrier W.carrier r (b*(r*s)) (q*(b*2^s*s))
        (2*(s*(s+1)) + 5) (q * (2*(s*(s+1)*(b*2^s*s)) + 2*(b*(r*s)) + 2*v)) src := by
  intro u v s b q
  obtain ⟨hs,hq,_⟩ := fieldSize u hu
  let : NeZero s := ⟨hs.ne'⟩
  let : Fact (Irreducible (BinaryField.candidate (BinaryField.modulus s))) :=
    ⟨BinaryField.modulus_irreducible hs⟩
  let K := BinaryField.Extension s
  let e : K ≃ₗ[Bit] Bits (Fin s) := BinaryField.powerCoordinates s
  let : Fintype K := Fintype.ofEquiv _ e.symm.toEquiv
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  let vars := ord.vars
  let rows := ord.rows
  let point := BinaryField.nodePath vars hq
  let l := BinaryField.fieldList (BinaryField.standard s)
  let row : R ↪ U × Fin b × Fin s := BinaryField.rowAddress vars rows
    (symbolBounds u v s (by omega) hv hs).1
  have hk : Fintype.card K = 2^Fintype.card (Fin s) := by
    rw [Fintype.card_fin]
    exact BinaryField.card
  obtain ⟨hvf,hdf,hgf,points,hrf⟩ := BinaryField.fieldLayers_spec (s := s) b
  have H : IsFieldProgram e points (BinaryField.fieldLayers s b) := by
    refine ⟨?_,hvf,?_,?_,?_⟩
    · simp [BinaryField.fieldList,BinaryField.standard]
    · simpa only [Fintype.card_fin] using hdf
    · simpa only [Fintype.card_fin] using hgf
    · simpa only [Fintype.card_fin] using hrf
  have h := groupReturn e hk points point (BinaryField.fieldLayers s b) ord row r H
    (cardOrder (BinaryField.slotOrder (BinaryField.standard s) r b))
    (cardOrder (BinaryField.arrayOrder (BinaryField.standard s) b))
  simp only [Fintype.card_fin] at h
  refine ⟨fun i => (row i).1,⟨Slot (Fin b) l r (Fin s)⟩,
    ⟨ArrayWire (Fin b) l (Fin s)⟩,_,?_,?_,h⟩
  · unfold fieldInstance
    dsimp only
    rw [orderedInstance_eq]
    rfl
  have he := (Fintype.card_congr (BinaryField.slotOrder (BinaryField.standard s) r b)).symm
  rw [Fintype.card_fin,show (BinaryField.standard s).length = s by simp [BinaryField.standard]] at he
  exact he

/-- Translate E.3 into the actual integer allocation, including field
arrays, both copies of the residuals and the selection layer. -/
theorem splitBudget (u v r : ℕ) (δ : ℝ) (hu : 1 < u) (hv : 0 < v)
    (hδ : 0 ≤ δ) (hg : (r : ℝ) ≤ (1/2-8*δ)*u)
    (hpad : (r : ℝ)*Nat.clog 2 u ≤ 6*δ*v)
    (hwide : u * Nat.clog 2 u ≤ v) :
    let s := Nat.clog 2 u
    let b := symbols u v s
    let slots := b*(r*s)
    let width := b*2^s*s
    (slots : ℝ) + v/2 ≤ (1-2*δ)*v ∧
      width ≤ 4*v ∧ slots ≤ v ∧
      2*(s*(s+1)*width) + 2*slots + 2*v ≤ (8*s*(s+1)+4)*v := by
  intro s b slots width
  obtain ⟨hs,_,hq⟩ := fieldSize u hu
  have hb : u*s*b ≤ v + u*s := (symbolBounds u v s (by omega) hv hs).2
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hq' : (2:ℝ)^s ≤ 2*u := by exact_mod_cast hq
  have hc : (u:ℝ)*s*b ≤ v+(u:ℝ)*s := by exact_mod_cast hb
  obtain ⟨ht,hw⟩ := TailEvaluation.paddedVolume u v r s b ((2:ℝ)^s) δ hu'
    (by positivity) (by positivity) (by positivity) (by positivity) hc hq' hg hpad
  have ht' : (slots:ℝ) + v/2 ≤ (1-2*δ)*v := by
    unfold slots
    push_cast
    linarith
  have hv' : (u:ℝ)*s ≤ v := by exact_mod_cast hwide
  have hw' : width ≤ 4*v := by
    have : (b:ℝ)*2^s*s ≤ 4*v := by linarith
    exact_mod_cast this
  have hsl : slots ≤ v := by
    have : (slots:ℝ) ≤ v := by nlinarith
    exact_mod_cast this
  refine ⟨ht',hw',hsl,?_⟩
  nlinarith [Nat.mul_le_mul_left (s*(s+1)) hw']

/-- A large degree class satisfies the two padding inequalities of E.3
as soon as its suffix retains the required gap. -/
theorem largeClass (u v m r : ℕ) (D : ℝ) (hu : 1 < u) (hum : u ≤ m)
    (hv : m^3 ≤ v) (hd : 8 ≤ D)
    (hgap : (r : ℝ) ≤ (u : ℝ)/2 - D/2) :
    let δ := D/(16*m)
    (r : ℝ) ≤ (1/2-8*δ)*u ∧
      (r : ℝ)*Nat.clog 2 u ≤ 6*δ*v ∧ u*Nat.clog 2 u ≤ v := by
  intro δ
  have hm : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hδ : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
  have he : δ * m = D / 16 := by unfold δ; field_simp
  have hs : Nat.clog 2 u ≤ m :=
    Nat.clog_le_of_le_pow (hum.trans (Nat.lt_two_pow_self).le)
  have hl : (m : ℝ)^3 ≤ v := by exact_mod_cast hv
  have hu' : (u : ℝ) ≤ m := by exact_mod_cast hum
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu' hδ]
  · calc
      _ ≤ (m:ℝ) * m := mul_le_mul (by linarith) (by exact_mod_cast hs)
        (by positivity) hm'.le
      _ ≤ 6*δ*(m:ℝ)^3 := by
        nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 6*δ*m by linarith)
          (sq_nonneg (m:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · exact (Nat.mul_le_mul hum hs).trans ((by nlinarith [Nat.mul_le_mul_left (m*m) hm] :
      m*m ≤ m^3).trans hv)

/-- One large class in the evaluation recursion. Outputs use exactly the
child variables of recursiveChildren. Both physical stages are independent
of the input. All bounds refer to their emitted CNOT layers. -/
theorem splitClass (U R : Type) [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (ord : RowOrders U R) (m L r : ℕ) (D : ℝ)
    (hu : 1 < Fintype.card U) (hum : Fintype.card U ≤ m)
    (hv : m^3 ≤ Fintype.card R) (hv' : Fintype.card R ≤ 2^(10*L))
    (hm : m ≤ 2^L) (hd : 8 ≤ D)
    (hgap : (r : ℝ) ≤ (Fintype.card U : ℝ)/2 - D/2) :
    let p := 10*L+1
    let V := 2 ^ Fintype.card U * Fintype.card R
    let δ := D/(16*m)
    ∃ (a : R → U) (T W : Index)
      (F : Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits (ChildCoeffs a T.carrier r))
      (G : Bits (ChildTables a T.carrier) →ₗ[Bit] Bits (R × Finset U))
      (A : CleanAddition F (CoeffWork a T.carrier r p))
      (B : CleanAddition G (Finset U × W.carrier)),
      Fintype.card T.carrier = sharedSize (Fintype.card U) (Fintype.card R) r ∧
      (∃ (src : GroupImage R T.carrier W.carrier) (b : BatchSource U R T.carrier p)
          (hv0 : 0 < Fintype.card R),
        GroupInstance.mk a T W src = fieldInstance ord r hu hv0 ∧
        B.layers = rejoinRows ord a src ∧ b.ord = ord ∧ b.data = src.data ∧
        A.layers = b.layers a r ∧
        b.data.table.work ≤ matrixSweep (Fintype.card T.carrier) (4*Fintype.card R)
          (2*(p*(p+1))+5) (Fintype.card R)) ∧
      G.comp ((childEval a r).comp F) = evaluateRows r ∧
      A.layers.length = 12*p+12 ∧
      A.layers.flatten.length ≤ Fintype.card (Active U r) * ((12*p+12)*(2^p)^2) ∧
      Fintype.card (CoeffWork a T.carrier r p) ≤ Fintype.card (Active U r) * (4*(2^p)^2) ∧
      B.layers.length ≤ 2*(L*(L+1))+5 ∧
      B.layers.flatten.length ≤ (8*L*(L+1)+4)*V ∧
      Fintype.card (Finset U × W.carrier) ≤ 4*V ∧
      (Fintype.card (ChildTables a T.carrier) : ℝ) ≤ (1-2*δ)*V := by
  intro p V δ
  let u := Fintype.card U
  let v := Fintype.card R
  let s := Nat.clog 2 u
  let b := symbols u v s
  have hpos : 0 < m := by omega
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hδ : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
  have hs : s ≤ L := Nat.clog_le_of_le_pow (hum.trans hm)
  obtain ⟨hg,ha,hw⟩ := largeClass u v m r D hu hum hv hd hgap
  obtain ⟨ht,hw',ht',hc⟩ := splitBudget u v r δ hu hv0 hδ hg ha hw
  obtain ⟨a,T,W,image,himage,hT,h⟩ := paddedGroup U R ord r hu hv0
  have hp : b*(r*s)+v ≤ 2^p := by
    unfold p
    rw [pow_succ]
    change b*(r*s) ≤ v at ht'
    change v ≤ 2^(10*L) at hv'
    omega
  obtain ⟨F,G,A,B,lb,hb,he,da,ga,wa,db,gb,wb,vol⟩ := h.factor p hp
  obtain ⟨src,hord,hdata,heq,hcost⟩ := hb
  refine ⟨a,T,W,F,G,A,B,hT,⟨image,src,hv0,himage,lb,hord,hdata,heq,?_⟩,he,da,ga,wa,?_,?_,?_,?_⟩
  · have hcard : Fintype.card W.carrier ≤ 4*v := by
      rw [Fintype.card_prod,Fintype.card_finset] at wb
      have hwc := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^Fintype.card U) wb
      exact hwc.le.trans hw'
    apply hcost.trans
    have hsp : s ≤ p := by unfold p; omega
    unfold matrixSweep
    gcongr
  · rw [db]
    change 2*(s*(s+1))+5 ≤ _
    gcongr
  · apply gb.trans
    apply (Nat.mul_le_mul_left (2^u) hc).trans
    change 2^u * ((8*s*(s+1)+4)*v) ≤ (8*L*(L+1)+4)*(2^u*v)
    rw [mul_left_comm]
    gcongr
  · rw [wb]
    apply (Nat.mul_le_mul_left (2^u) hw').trans
    exact le_of_eq (mul_left_comm _ _ _)
  · let n := Fintype.card (ChildTables a T.carrier)
    have hvol : (2:ℝ)*n ≤ (2:ℝ)^u * (2*((b*(r*s) : ℕ) : ℝ)+v) := by
      exact_mod_cast vol
    change ((b*(r*s) : ℕ) : ℝ) + (v:ℝ)/2 ≤ (1-2*δ)*v at ht
    change (n:ℝ) ≤ (1-2*δ)*((2^u*v : ℕ):ℝ)
    push_cast
    linarith [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2^u by positivity)]

end
end QLDPCEncoding.AdditiveFFT
