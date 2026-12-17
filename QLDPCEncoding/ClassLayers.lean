import QLDPCEncoding.TaskTransition
import QLDPCEncoding.MaskScan
import QLDPCEncoding.WireOrder

namespace QLDPCEncoding.AdditiveFFT

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L : ℕ} {D : ℝ}

structure PairedLayers (J I O : Type) where
  inputs : Type
  outputs : Type
  temp : Type
  scratch : Type
  temps : WireOrder temp
  extras : WireOrder scratch
  ports : ChildPorts J inputs outputs
  prepare : List (List (CNOT (AdditionWires I inputs temp)))
  restore : List (List (CNOT (AdditionWires outputs O scratch)))

abbrev ClassLayers (U R : Type) [Fintype U] [Fintype R] (m r : ℕ) :=
  PairedLayers (Lane m (Fintype.card U) (Fintype.card R) r) (Σ _ : Active U r, R) (R × Finset U)

def directPorts (ord : RowOrders U R) (r : ℕ) (h : Fintype.card R < m^3) :
    ChildPorts (Lane m (Fintype.card U) (Fintype.card R) r)
      (Σ _ : Active U r, R) (R × Finset U) :=
  Request.ports (p := 0) .leaf ord h

def fieldPorts (ord : RowOrders U R) (r : ℕ) (g : GroupInstance U R)
    (he : extraRows m (Fintype.card U) (Fintype.card R) r = Fintype.card g.slots.carrier) :
    ChildPorts (Lane m (Fintype.card U) (Fintype.card R) r)
      (ChildCoeffs g.assign g.slots.carrier r) (ChildTables g.assign g.slots.carrier) :=
  ⟨⟨g.slots.carrier ⊕ R⟩,fun j =>
    ⟨@Index.mk _ (childFinite (T := g.slots.carrier) g.assign j)
      (childDec (T := g.slots.carrier) g.assign j),r,childOrder ord g.assign j⟩,
    fun _ => false,((finCongr he).trans g.source.data.cols).sumCongr ord.rows,
    subInputs g.assign r,subOutputs g.assign⟩

def fieldClass (ord : RowOrders U R) (m r p : ℕ) (g : GroupInstance U R) :
    Option (ClassLayers U R m r) :=
  if h : Fintype.card g.slots.carrier + Fintype.card R ≤ 2^p ∧
      extraRows m (Fintype.card U) (Fintype.card R) r = Fintype.card g.slots.carrier then
    let A := Suffix.scanBatch ord.vars r ord.rows g.source.data.cols g.assign h.1
      g.source.data.table.value
    let e := (Equiv.refl (Σ _ : Active U r, R)).sumCongr
      ((childLayout (T := g.slots.carrier) g.assign r).symm.sumCongr
        (Equiv.refl (CoeffWork g.assign g.slots.carrier r p)))
    some ⟨_,_,_,_,
      WireOrder.coefficients ord g.source.data.cols g.assign r p,
      (WireOrder.masks ord.vars).pairs (WireOrder.numbered g.source.wires),
      fieldPorts ord r g h.2,CNOT.embedLayers e.toEmbedding A.value,rejoinRows ord g.assign g.source⟩
  else none

/-- Both schedules from the ordered row and variable sets. There is no
choice of a transition, a linear map or an elimination witness in this definition. -/
def classLayers (ord : RowOrders U R) (m p r : ℕ) : Option (ClassLayers U R m r) :=
  if h : Fintype.card R < m^3 then
    some ⟨_,_,_,_,.empty,.empty,directPorts ord r h,copyRows (coefficientOrder ord r),copyRows (valueOrder ord)⟩
  else if h : 1 < Fintype.card U ∧ 0 < Fintype.card R then
    fieldClass ord m r p (fieldInstance ord r h.1 h.2)
  else none

theorem Issued.layers {ord : RowOrders U R} {q : Request U R r p} {scratch : Index}
    {ls : List (List (CNOT (AdditionWires q.bank.carrier (R × Finset U) scratch.carrier)))}
    (h : Issued ord q scratch ls) (hp : q.planned m) :
    ∃ a b, classLayers ord m p r = some ⟨_,_,_,_,a,b,q.ports ord hp,q.preLayers ord,ls⟩ := by
  cases h with
  | direct =>
    change Fintype.card R < m^3 at hp
    rw [classLayers,dif_pos hp]
    exact ⟨_,_,rfl⟩
  | field s W src hu hv hg ho hd =>
    have ht : m^3 ≤ Fintype.card R := hp.1
    have hl : extraRows m (Fintype.card U) (Fintype.card R) r =
        Fintype.card s.shared.carrier := (if_neg (not_lt.mpr ht)).trans hp.2.symm
    rw [classLayers,dif_neg (not_lt.mpr ht),dif_pos (And.intro hu hv),← hg]
    simp only [fieldClass,dif_pos (And.intro s.source.fits hl),Suffix.scanBatch_eq,Request.preLayers]
    unfold fieldPorts
    rw [← hd,← ho]
    exact ⟨_,_,rfl⟩

theorem Transition.classLayers_spec {t : Task} (s : Transition t m L D)
    (i : Degree (Fin (10*L)) t.cap) :
    let ord := rowOrders (Equiv.refl (Fin (10*L))) (Equiv.refl (Fin (t.dim-10*L))) i
    let c := s.groups i
    ∃ a b, classLayers ord m (10*L+1) (t.cap-i.val) =
      some ⟨_,_,_,_,a,b,c.ports,c.request.preLayers ord,c.B.layers⟩ := by
  dsimp only
  rw [← s.ordered]
  exact (s.groups i).issued.layers (s.groups i).planned

end QLDPCEncoding.AdditiveFFT
