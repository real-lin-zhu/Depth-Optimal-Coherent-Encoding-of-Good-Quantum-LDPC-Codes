import QLDPCEncoding.SparseRows

namespace QLDPCEncoding.FastLine
open TailProjection DegreeCorrection

variable {I J : Type}

def relabelRows (e : I ≃ J) (a : TailImage I) : TailImage J :=
  ⟨a.1,CNOT.embedLayers (e.sumCongr (e.sumCongr (Equiv.refl a.1.carrier))).toEmbedding a.2⟩

variable [DecidableEq I] [DecidableEq J] {a : TailImage I} {T : Endomorphism I} {u : Cost}

theorem Issued.renumber (ha : Issued a T u) (e : I ≃ J) (R : Endomorphism J)
    (he : ∀ (x : Bits J) i, R x (e i) = T (x ∘ e) i) :
    Issued (relabelRows e a) R u := by
  obtain ⟨A,hl,hg,hd,hw⟩ := ha
  have h : R = (LinearEquiv.funCongrLeft Bit Bit e.symm).toLinearMap.comp
      (T.comp (LinearEquiv.funCongrLeft Bit Bit e).toLinearMap) := by
    apply LinearMap.ext
    intro x
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change R x (e i) = T (x ∘ e) (e.symm (e i))
    rw [e.symm_apply_apply,he]
  rw [h]
  refine ⟨A.reindex e e,?_,(A.reindex_resources e e).1.le.trans hg,
    (A.reindex_resources e e).2.le.trans hd,hw⟩
  simp only [relabelRows,hl]; rfl

variable {G : Type} [Fintype G] [DecidableEq G] [Fintype I]

def columns (o : VisitOrder G) (r : TailImage I) : TailImage (I × G) :=
  let e := Equiv.prodComm G I
  ⟨AdditiveFFT.Bank.ordered ((AdditiveFFT.WireOrder.labels o).pairs r.1.order),repeatRows o e e r.2⟩

variable [Group G]

theorem issuedColumns (o : VisitOrder G) (B : Matrix I I Bit) (hb : Issued a B.mulVecLin u) :
    Issued (columns o a) (regularLine (liftQuotient G B))
      ⟨Fintype.card G * u.gates,u.depth,Fintype.card G * u.work⟩ := by
  obtain ⟨A,hl,hg,hd,hw⟩ := hb
  let e := Equiv.prodComm G I
  let F := A.parallelOn o.items o.unique o.all
  let r : TailImage (G × I) := ⟨AdditiveFFT.Bank.ordered ((AdditiveFFT.WireOrder.labels o).pairs a.1.order),F.layers⟩
  have hp : Issued r (CleanAddition.fiberMap G B.mulVecLin)
      ⟨Fintype.card G*u.gates,u.depth,Fintype.card G*u.work⟩ := by
    obtain ⟨g,d⟩ := A.parallelOn_resources o.items o.unique o.all
    have hn : o.items.length = Fintype.card G := (AdditiveFFT.WireOrder.labels o).length
    rw [hn] at g
    refine ⟨F,rfl,g.le.trans (Nat.mul_le_mul_left _ hg),d.le.trans hd,?_⟩
    change Fintype.card (G × a.1.carrier) ≤ _
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ hw
  rw [liftQuotient,regularLine_local]
  simp only [columns,hl]
  exact hp.renumber e _ (fun _ _ => rfl)

end QLDPCEncoding.FastLine
