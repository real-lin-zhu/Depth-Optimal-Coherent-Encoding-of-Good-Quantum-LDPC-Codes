import QLDPCEncoding.OrderedSitesRank

namespace QLDPCEncoding.TailEvaluation
open Finset AdditiveFFT
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (E : Finset (Finset I)) (h : ClosedBelow E)
    (T : E → Bits R →ₗ[Bit] Bits R)

noncomputable def sandwich (e : J × E ↪ R × E) : Bits (J × E) →ₗ[Bit] Bits (J × E) :=
  let Z := CleanAddition.fiberMap R (zeta E h)
  (LinearMap.pi fun i => LinearMap.proj (e i)).comp
    (Z.comp ((sites E T).comp (Z.comp (CleanAddition.padTarget e))))

def rankGates (m j n p : ℕ) := 3*j + 4*n*(1+2*m) + 2*siteCost n p
def rankSpace (n p : ℕ) := 5*n + 3*(n*2^p)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev RankWork (R : Type) (p : ℕ) :=
  (((R × E) ⊕ Empty) ⊕ ((R × E) ⊕ (R × Empty))) ⊕
    (((R × E) ⊕ SiteWork E R p) ⊕ ((R × E) ⊕ (R × Empty)))

variable (v : VisitOrder I) (o : VisitOrder E) (j : VisitOrder (J × E))
    (r : Fin (Fintype.card R) ≃ R) (M : E → Matrix R R Bit)

def rankRows (e : J × E ↪ R × E)
    (a : List (List (CNOT (AdditionWires (J × E) (R × E) Empty))))
    (z : List (List (CNOT (AdditionWires (R × E) (R × E) (R × Empty)))))
    {p : ℕ} (b : List (List (CNOT (AdditionWires (R × E) (R × E) (SiteWork E R p))))) :=
  let x := (Pass.start a).link (Pass.start z)
  let y := (Pass.start b).link (Pass.start z)
  let u := x.link y
  let q : Pass (J × E) (J × E) (RankWork E R p) := ⟨u.layers,e.trans u.output⟩
  q.publish j

def sandwichLayers (e : J × E ↪ R × E) {p : ℕ} (hp : Fintype.card R ≤ 2^p) :=
  rankRows E j e (CNOT.embedLayers (CleanAddition.padPlacement e) (copyRows j))
    (parallelZetaLayers E h (WireOrder.numbered r).toVisitOrder v o)
    (siteLayers E o r M hp)

theorem sandwichCircuit (hm : ∀ i, (M i).mulVecLin = T i)
    (e : J × E ↪ R × E) (p : ℕ) (hp : Fintype.card R ≤ 2^p) :
    ∃ A : CleanAddition (sandwich E h T e) (RankWork E R p),
      A.layers.length = 8*Fintype.card I + 24*p + 31 ∧
      A.layers.flatten.length ≤ rankGates (Fintype.card I) (Fintype.card J)
        (Fintype.card R) p * E.card ∧
      Fintype.card (RankWork E R p) = rankSpace (Fintype.card R) p * E.card ∧
      A.layers = sandwichLayers E h v o j r M e hp := by
  obtain ⟨C,d,g,hc⟩ := copyLeaf j
  obtain ⟨A,da,ga,ha⟩ := C.padded e
  obtain ⟨Z,dz,gz,hz⟩ := parallelZeta E h (WireOrder.numbered r).toVisitOrder v o
  obtain ⟨B,db,gb,w,hb⟩ := siteCircuit E T o r M hm p hp
  let X := (Forward.start A).link (Forward.start Z)
  let Y := (Forward.start B).link (Forward.start Z)
  let P := X.link Y
  have hr : ∀ x, P.prog.run (Sum.elim x 0) ∘ e.trans P.output = sandwich E h T e x := by
    intro x
    exact funext fun i => congrFun (P.correct x) (e i)
  let U : Forward (sandwich E h T e) (RankWork E R p) := ⟨P.prog,e.trans P.output,hr⟩
  obtain ⟨Q,gq,dq,hq⟩ := U.publishOrdered j
  change _ = 2*P.prog.depth+1 at dq
  change _ = 2*P.prog.gates+_ at gq
  refine ⟨Q,?_,?_,?_,?_⟩
  · rw [dq,(Forward.linkCost _ _).2,(Forward.linkCost _ _).2,(Forward.linkCost _ _).2]
    change 2*(A.layers.length + Z.layers.length + (B.layers.length + Z.layers.length))+1 = _
    rw [da,d,dz,db]
    omega
  · rw [gq,(Forward.linkCost _ _).1,(Forward.linkCost _ _).1,(Forward.linkCost _ _).1]
    change 2*(A.layers.flatten.length + Z.layers.flatten.length +
      (B.layers.flatten.length + Z.layers.flatten.length)) + _ ≤ _
    have he : A.layers.flatten.length = Fintype.card J * E.card := by
      rw [ga,g,Fintype.card_prod,Fintype.card_coe]
    rw [he,Fintype.card_prod,Fintype.card_coe]
    unfold rankGates
    nlinarith
  · simp only [RankWork,Fintype.card_sum,Fintype.card_prod,Fintype.card_empty,Fintype.card_coe,w,rankSpace]
    ring
  · rw [hq]
    change rankRows E j e A.layers Z.layers B.layers = _
    rw [ha,hc,hz,hb]
    rfl
end QLDPCEncoding.TailEvaluation
