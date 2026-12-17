import QLDPCEncoding.ForestBatchWork

namespace QLDPCEncoding.AdditiveFFT
open ClassEmission
variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L : ℕ} {D : ℝ}

def runField (ord : RowOrders U R) (m r p : ℕ) (g : GroupInstance U R) :
    Option (Counted (ClassLayers U R m r)) :=
  if h : Fintype.card g.slots.carrier + Fintype.card R ≤ 2^p ∧
      extraRows m (Fintype.card U) (Fintype.card R) r = Fintype.card g.slots.carrier then
    let A := Suffix.scanBatch ord.vars r ord.rows g.source.data.cols g.assign h.1
      g.source.data.table.value
    let e := (Equiv.refl (Σ _ : Active U r, R)).sumCongr
      ((childLayout (T := g.slots.carrier) g.assign r).symm.sumCongr
        (Equiv.refl (CoeffWork g.assign g.slots.carrier r p)))
    let back := ClassEmission.emit ord g.assign g.source
    some ⟨⟨_,_,_,_,
      WireOrder.coefficients ord g.source.data.cols g.assign r p,
      (WireOrder.masks ord.vars).pairs (WireOrder.numbered g.source.wires),
      fieldPorts ord r g h.2,CNOT.embedLayers e.toEmbedding A.value,back.value⟩,
      A.work + (groupFieldCost (Fintype.card U) (Fintype.card R) + g.source.data.table.work) + back.work⟩
  else none

/-- Both schedules from the ordered row and variable sets. There is no
choice of a transition, a linear map or an elimination witness in this definition. -/
def runClass (ord : RowOrders U R) (m p r : ℕ) : Option (Counted (ClassLayers U R m r)) :=
  if h : Fintype.card R < m^3 then
    let d := ClassEmission.direct ord r
    some ⟨⟨_,_,_,_,.empty,.empty,directPorts ord r h,d.value.1,d.value.2⟩,d.work⟩
  else if h : 1 < Fintype.card U ∧ 0 < Fintype.card R then
    runField ord m r p (fieldInstance ord r h.1 h.2)
  else none

theorem Issued.run {ord : RowOrders U R} {q : Request U R r p} {scratch : Index}
    {ls : List (List (CNOT (AdditionWires q.bank.carrier (R × Finset U) scratch.carrier)))}
    (h : Issued ord q scratch ls) (hp : q.planned m) :
    ∃ c, runClass ord m p r = some c ∧ classLayers ord m p r = some c.value ∧
      c.work ≤ q.batchWork + bill (Fintype.card U) (Fintype.card R) ls.length ls.flatten.length := by
  cases h with
  | direct =>
    change Fintype.card R < m^3 at hp
    rw [runClass,classLayers,dif_pos hp,dif_pos hp]
    refine ⟨_,rfl,?_,?_⟩
    · simp only [direct_eq]
    · rw [Request.batchWork,zero_add]
      exact direct_work ord r _ _
  | field s W src hu hv hg ho hd =>
    have ht : m^3 ≤ Fintype.card R := hp.1
    have hl : extraRows m (Fintype.card U) (Fintype.card R) r =
        Fintype.card s.shared.carrier := (if_neg (not_lt.mpr ht)).trans hp.2.symm
    simp only [runClass,classLayers,dif_neg (not_lt.mpr ht),dif_pos (And.intro hu hv)]
    rw [← hg]
    simp only [runField,fieldClass,dif_pos (And.intro s.source.fits hl)]
    refine ⟨_,rfl,?_,?_⟩
    · rw [emit_eq]
    · simp only [Request.batchWork,Split.cached,BatchSource.matrix,ho,hd]
      exact Nat.add_le_add_left (emit_work ord s.assign src) _

theorem ClassPlan.run (z : ClassPlan U R m L r D) :
    ∃ c, runClass z.order m (10*L+1) r = some c ∧
      classLayers z.order m (10*L+1) r = some c.value ∧ c.work ≤ z.localWork :=
  z.issued.run z.planned

end QLDPCEncoding.AdditiveFFT
