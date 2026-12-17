import QLDPCEncoding.OrderedBinary
import QLDPCEncoding.PublishOrdered

namespace QLDPCEncoding.TailEvaluation
open Finset AdditiveFFT
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (E : Finset (Finset I)) (h : ClosedBelow E)

def parallelZetaLayers (r : VisitOrder R) (v : VisitOrder I) (o : VisitOrder E) :=
  let e := (Equiv.prodSumDistrib R (↥E) (E ⊕ Empty)).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib R (↥E) Empty))
  CNOT.embedLayers e.toEmbedding (CNOT.parallelOn r.items (zetaRows h v o))

theorem parallelZeta (r : VisitOrder R) (v : VisitOrder I) (o : VisitOrder E) :
    ∃ A : CleanAddition (CleanAddition.fiberMap R (zeta E h)) (R × Empty),
      A.layers.length = 1+2*Fintype.card I ∧
      A.layers.flatten.length ≤ Fintype.card R * (E.card+2*(Fintype.card I*E.card)) ∧
      A.layers = parallelZetaLayers E h r v o := by
  obtain ⟨C,d,g,hc⟩ := zetaRows_spec h v o
  obtain ⟨gp,dp⟩ := C.parallelOn_resources r.items r.unique r.all
  refine ⟨C.parallelOn r.items r.unique r.all,dp.trans d,?_,?_⟩
  · rw [gp,show r.items.length = Fintype.card R from (AdditiveFFT.WireOrder.labels r).length]
    exact Nat.mul_le_mul_left _ g
  · simp only [CleanAddition.parallelOn,hc]; rfl

variable (T : E → Bits R →ₗ[Bit] Bits R)

def sites : Bits (R × E) →ₗ[Bit] Bits (R × E) where
  toFun x p := T p.2 (fun i => x (i,p.2)) p.1
  map_add' x y := by
    funext p
    exact congrFun ((T p.2).map_add (fun i => x (i,p.2)) (fun i => y (i,p.2))) p.1
  map_smul' a x := by
    funext p
    exact congrFun ((T p.2).map_smul a (fun i => x (i,p.2))) p.1

def siteLayout : (Σ _ : E, R) ≃ R × E where
  toFun p := (p.2,p.1)
  invFun p := ⟨p.2,p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def siteCost (n p : ℕ) := 2*RowMap.copyCost n p + 2*(n*n) + 4*RowMap.copyCost n p +
  2*(n*2^p) + 2*n

abbrev SiteWork (R : Type) (p : ℕ) := Σ _ : E, RowMap.Scratch R R (Fin p) (Fin p)

set_option synthInstance.maxSize 4096

def siteLayers (o : VisitOrder E) (r : Fin (Fintype.card R) ≃ R)
    (M : E → Matrix R R Bit) {p : ℕ} (hp : Fintype.card R ≤ 2^p) :=
  let a := fun i => RowMap.binaryLayers r hp (M i)
  let ls := (List.range (12*p+12)).map fun k => o.items.flatMap fun i =>
    (if h : k < (a i).length then (a i)[k] else []).map
      (CNOT.embed (TableProgram.slot (W := fun _ : E =>
        AdditionWires R R (RowMap.Scratch R R (Fin p) (Fin p))) i))
  let b := CleanAddition.tableLayout (X := fun _ : E => R) (Y := fun _ => R)
    (V := fun _ => RowMap.Scratch R R (Fin p) (Fin p))
  let e := siteLayout (R := R) E
  CNOT.embedLayers (e.sumCongr (e.sumCongr (Equiv.refl (SiteWork E R p)))).toEmbedding
    (CNOT.embedLayers b.toEmbedding ls)

omit [Fintype I] in
theorem siteCircuit (o : VisitOrder E) (r : Fin (Fintype.card R) ≃ R)
    (M : E → Matrix R R Bit) (hm : ∀ i, (M i).mulVecLin = T i)
    (p : ℕ) (hp : Fintype.card R ≤ 2^p) :
    ∃ A : CleanAddition (sites E T) (SiteWork E R p),
      A.layers.length = 12*p+12 ∧ A.layers.flatten.length ≤ E.card * siteCost (Fintype.card R) p ∧
      Fintype.card (SiteWork E R p) = E.card * (3*(Fintype.card R*2^p)+Fintype.card R) ∧
      A.layers = siteLayers E o r M hp := by
  rw [← funext hm]
  choose A d g ha using fun i => RowMap.binaryLayers_spec r hp (M i)
  obtain ⟨B,hb,db,gb⟩ := CleanAddition.orderedTables o.items o.unique o.all A _ (fun i => (d i).le)
  let e := siteLayout (R := R) E
  obtain ⟨gg,dd⟩ := B.reindex_resources e e
  refine ⟨B.reindex e e,dd.trans db,?_,?_,?_⟩
  · rw [gg,gb]
    have hg := sum_le_sum (s := univ) fun i _ => g i
    simpa [siteCost] using hg
  · rw [Fintype.card_sigma]
    simp only [RowMap.scratch,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    ring
  · simp only [CleanAddition.reindex,hb,TableProgram.place,TableProgram.inOrder,
      TableProgram.merge,TableProgram.layerAt,TableProgram.stage,ha]
    rfl

end QLDPCEncoding.TailEvaluation
