import QLDPCEncoding.OrderedCopy
import QLDPCEncoding.GroupPlan

namespace QLDPCEncoding.AdditiveFFT
noncomputable section

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]

/-- Data retained for a large group. The coefficient schedule and
the evaluation on its smaller domains use the same source labels. -/
structure Split (U R : Type) [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (r p : ℕ) where
  assign : R → U
  shared : Index
  F : Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits (ChildCoeffs assign shared.carrier r)
  A : CleanAddition F (CoeffWork assign shared.carrier r p)
  source : BatchSource U R shared.carrier p
  construction : source.data.table.work ≤ matrixSweep (Fintype.card shared.carrier)
    (4*Fintype.card R) (2*(p*(p+1))+5) (Fintype.card R)
  compiled : A.layers = source.layers assign r
  depth : A.layers.length = 12*p+12
  gates : A.layers.flatten.length ≤ Fintype.card (Active U r) * ((12*p+12)*(2^p)^2)
  space : Fintype.card (CoeffWork assign shared.carrier r p) ≤
    Fintype.card (Active U r) * (4*(2^p)^2)

inductive Request (U R : Type) [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (r p : ℕ) where
  | leaf
  | more (s : Split U R r p)

variable {r p : ℕ}

def Request.bank : Request U R r p → Index
  | .leaf => ⟨R × Finset U⟩
  | .more s => ⟨ChildTables s.assign s.shared.carrier⟩

def Request.result (q : Request U R r p) :
    Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits q.bank.carrier :=
  match q with
  | .leaf => evaluateRows r
  | .more s => (childEval s.assign r).comp s.F

def Request.recursiveVolume : Request U R r p → ℕ
  | .leaf => 0
  | .more s => Fintype.card (ChildTables s.assign s.shared.carrier)

def Request.directVolume : Request U R r p → ℕ
  | .leaf => 2^Fintype.card U * Fintype.card R
  | .more _ => 0

def Request.planned (m : ℕ) : Request U R r p → Prop
  | .leaf => Fintype.card R < m^3
  | .more s => m^3 ≤ Fintype.card R ∧
      Fintype.card s.shared.carrier = sharedSize (Fintype.card U) (Fintype.card R) r

/-- A degree class uses either the ordered direct copy or the very
same field transform that supplied its interpolation matrix. -/
inductive Issued (ord : RowOrders U R) :
    (q : Request U R r p) → (scratch : Index) →
      List (List (CNOT (AdditionWires q.bank.carrier (R × Finset U) scratch.carrier))) → Prop
  | direct : Issued ord .leaf ⟨Empty⟩ (copyRows (valueOrder ord))
  | field (s : Split U R r p) (W : Index)
      (src : GroupImage R s.shared.carrier W.carrier)
      (hu : 1 < Fintype.card U) (hv : 0 < Fintype.card R)
      (h : GroupInstance.mk s.assign s.shared W src = fieldInstance ord r hu hv)
      (ho : s.source.ord = ord) (hd : s.source.data = src.data) :
      Issued ord (.more s) ⟨Finset U × W.carrier⟩ (rejoinRows ord s.assign src)

structure ClassPlan (U R : Type) [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (m L r : ℕ) (D : ℝ) where
  request : Request U R r (10*L+1)
  planned : request.planned m
  scratch : Index
  G : Bits request.bank.carrier →ₗ[Bit] Bits (R × Finset U)
  B : CleanAddition G scratch.carrier
  order : RowOrders U R
  issued : Issued order request scratch B.layers
  correct : G.comp request.result = evaluateRows r
  depth : B.layers.length ≤ 2*(L*(L+1))+5
  gates : B.layers.flatten.length ≤ (8*L*(L+1)+4)*(2^Fintype.card U * Fintype.card R)
  space : Fintype.card scratch.carrier ≤ 4*(2^Fintype.card U * Fintype.card R)
  live : (request.recursiveVolume : ℝ) ≤ (1-2*(D/(16*m)))*
    (2^(Fintype.card U) * (Fintype.card R : ℝ))
  leaves : request.directVolume ≤ 2^Fintype.card U * m^3

/-- The class threshold in E.1 is applied separately at each degree. -/
theorem planClass (U R : Type) [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (ord : RowOrders U R) (m L r : ℕ) (D : ℝ)
    (hu : 1 < Fintype.card U) (hum : Fintype.card U ≤ m)
    (hv : Fintype.card R ≤ 2^(10*L))
    (hm : m ≤ 2^L) (hd : 8 ≤ D)
    (hgap : (r : ℝ) ≤ (Fintype.card U : ℝ)/2 - D/2) :
    ∃ c : ClassPlan U R m L r D, c.order = ord := by
  by_cases h : m^3 ≤ Fintype.card R
  · obtain ⟨a,T,W,F,G,A,B,hT,⟨image,src,hv0,himage,lb,hord,hdata,hsrc,hcost⟩,he,da,ga,wa,db,gb,wb,hvol⟩ :=
      splitClass U R ord m L r D hu hum h hv hm hd hgap
    let s : Split U R r (10*L+1) := ⟨a,T,F,A,src,hcost,hsrc,da,ga,wa⟩
    refine ⟨⟨.more s,⟨h,hT⟩,⟨Finset U × W.carrier⟩,G,B,ord,?_,
      he,db,gb,wb,?_,Nat.zero_le _⟩,rfl⟩
    · rw [lb]
      exact Issued.field s W image hu hv0 himage hord hdata
    push_cast at hvol
    exact hvol
  · obtain ⟨B,db,gb,lb⟩ := copyLeaf (valueOrder ord)
    refine ⟨⟨.leaf,Nat.lt_of_not_le h,⟨Empty⟩,LinearMap.id,B,ord,?_,rfl,
      ?_,?_,?_,?_,?_⟩,rfl⟩
    · rw [lb]
      exact Issued.direct
    · exact db.le.trans (by omega)
    · refine gb.le.trans ?_
      rw [Fintype.card_prod,Fintype.card_finset,mul_comm]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · exact Nat.zero_le _
    · have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hmu : (Fintype.card U : ℝ) ≤ m := by exact_mod_cast hum
      have he : D/(16*m) ≤ (1:ℝ)/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [Request.recursiveVolume,Nat.cast_zero]
      exact mul_nonneg (by linarith) (by positivity)
    · exact Nat.mul_le_mul_left _ (by omega)

end
end QLDPCEncoding.AdditiveFFT
