import QLDPCEncoding.RecursiveCall
import QLDPCEncoding.KernelProgram

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine
variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X) (k : ℕ) (hz : 2^(k+1) < T.size)
  (a : Call I X)

local notation "G" => Binary T.size × X

def compile : Generator I G := fun ts =>
  (program o edges T h b rows xo k hz ts).bind (a.apply rows Prod.snd ts)

noncomputable def budget (cost : Terms I X → Cost) (ts : Terms I G) : Cost :=
  let j := Fintype.card (I × X)
  let z := 2^(k+1)
  let l := solveBudget j T.size z (lowSet T.size z).card
  let w := solveBudget j T.size z (highSet T.size z).card
  let n := Fintype.card ((I × X) × Binary T.size)
  let u : Cost := ⟨ts.length * Fintype.card G, ts.length, 0⟩
  correctionCost n u l (a.trial cost rows Prod.snd ts n (Fintype.card (Binary T.size)) z u) w

set_option maxHeartbeats 1400000 in
theorem compile_correct [Nonempty I]
    (hgap : 256*Real.sqrt T.size*Nat.clog 2 (T.size+2) ≤ (2:ℝ)^(k+1))
    (cost : Terms I X → Cost)
    (ha : letI := o.group h
          a.Valid cost) :
    letI := (binaryOps o edges T).group b
    Correct (compile o edges T h b rows xo k hz a) (budget T rows k a cost) := by
  let g := (binaryOps o edges T).group b
  intro ts M hG hu ht
  obtain ⟨result,hr,first,next⟩ := program_spec o edges T h b rows xo k hz hgap ts M hG hu ht
  let _ := o.group h
  let _ : Monoid G := g.toMonoid
  let s := splitSelf o edges T h b
  let d := binaryOps o edges T
  let f := d.rightOrder o.unit (d.pair_left o.unit s) (d.pair_right o.unit s)
  let p := lower o edges T h b
  have hp : ∀ x, p (f x) = x.1 := by
    rintro ⟨x,v⟩
    change o.mul x o.unit = x
    exact mul_one x
  let j := Fintype.card (I × X)
  let z := 2^(k+1)
  let l := solveBudget j T.size z (lowSet T.size z).card
  let w := solveBudget j T.size z (highSet T.size z).card
  let size := Fintype.card ((I × X) × Binary T.size)
  have hc := Call.issue p f hp (layout_spec o edges T h b I) rows ts M hG hu ht
    result size z (sparseCost M.val) l w a cost ha first next
  obtain ⟨c,he,hi⟩ := hc
  refine ⟨c,?_,?_⟩
  · rw [compile,hr]
    exact he
  · unfold budget
    dsimp only
    rw [ht.length_eq]
    exact hi

end QLDPCEncoding.AddressOps.Edge
