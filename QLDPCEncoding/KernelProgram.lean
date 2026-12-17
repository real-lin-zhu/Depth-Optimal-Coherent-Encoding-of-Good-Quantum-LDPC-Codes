import QLDPCEncoding.AddressGroup
import QLDPCEncoding.ColumnProgram

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination AdditiveFFT FastLine InverseListing
variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)

local notation "G" => Binary T.size × X
def lower :
  letI := o.group h
  letI g := (binaryOps o edges T).group b
  letI : MulOne G := g.toMulOne
  letI : Mul G := g.toMul
  letI : One G := g.toOne
  G →* X :=
  letI := o.group h
  letI g := (binaryOps o edges T).group b
  letI : MulOne G := g.toMulOne
  letI : Mul G := g.toMul
  letI : One G := g.toOne
  { toFun := Prod.snd
    map_one' := rfl
    map_mul' _ _ := rfl }

theorem lower_size [Fintype X] :
  letI := o.group h
  letI g := (binaryOps o edges T).group b
  Nat.card (G ⧸ (lower o edges T h b).ker) = Fintype.card X := by
  letI := o.group h
  letI g := (binaryOps o edges T).group b
  letI : MulOne G := g.toMulOne
  letI : Mul G := g.toMul
  letI : One G := g.toOne
  have hs : Function.Surjective (lower o edges T h b) := fun x => ⟨(1,x),rfl⟩
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv).trans
    Nat.card_eq_fintype_card

theorem lower_square :
  letI := o.group h
  letI g := (binaryOps o edges T).group b
  ∀ u : (lower o edges T h b).ker, u ^ 2 = 1 := by
  letI := o.group h
  letI g := (binaryOps o edges T).group b
  letI : MulOne G := g.toMulOne
  letI : Mul G := g.toMul
  letI : One G := g.toOne
  intro u
  let s := splitSelf o edges T h b
  obtain ⟨⟨v,x⟩,hx⟩ := u
  change x = o.unit at hx
  subst x
  rw [pow_two]
  apply Subtype.ext
  change ((v,o.unit) : G) * (v,o.unit) = 1
  have hv : ((v*v,o.unit) : G) = (v,o.unit) * (v,o.unit) := s.kernel v v
  rw [← hv,← pow_two,binarySquare]
  rfl

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X)

def addressOrder : Fin (2^T.size*q) ≃ G :=
  finProdFinEquiv.symm.trans ((finFunctionFinEquiv.symm.trans Multiplicative.ofAdd).prodCongr xo)

def program (k : ℕ) (hz : 2^(k+1) < T.size) (ts : List (TranslationTerm I I G)) :
    Option (KernelPair I G (I × X)) :=
  letI g := (binaryOps o edges T).group b
  let f := layout o edges T h b I
  let go := addressOrder T xo
  let order := finProdFinEquiv.symm.trans (rows.prodCongr go)
  let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
  let a := InverseListing.columns order rows ts (2^(Nat.log 2 (2*(r*q))+1)-1)
  let w := columnWidth r q T.size
  match (prepare jo f (maskOrder T.size) order rows a.value w).value with
  | none => none
  | some x => kernelLayers k hz f jo (maskOrder T.size) (WireOrder.numbered go).toVisitOrder ts x

/-- The metered coefficient generator supplies exactly the input to
the subsequent kernel. Its estimate includes the routed bit requests. -/
theorem program_constants (k : ℕ) (hz : 2^(k+1) < T.size)
    (ts : List (TranslationTerm I I G)) (pr : 0 < r) (pq : 0 < q)
    (hr : r ≤ T.size) (hq : q ≤ T.size) :
    letI := (binaryOps o edges T).group b
    ∀ a : Arithmetic G,
    let f := layout o edges T h b I
    let go := addressOrder T xo
    let order := finProdFinEquiv.symm.trans (rows.prodCongr go)
    let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
    let c := constants jo order rows a (placed o.unit a) ts q (columnWidth r q T.size)
    (∃ x, c.value = some x ∧ program o edges T h b rows xo k hz ts =
      kernelLayers k hz f jo (maskOrder T.size) (WireOrder.numbered go).toVisitOrder ts x) ∧
    c.work ≤ (2^T.size*q)*(1+T.size)^5*
      ((1+4*(1+ts.length*(32*(3*T.size+1+1)^2+2*a.limit+5)))+(4*a.limit+8)+1000) := by
  let _ := (binaryOps o edges T).group b
  intro a f go order jo c
  obtain ⟨he,hw⟩ := constants_spec jo order rows a (placed o.unit a) ts f (maskOrder T.size)
    (placed_spec o edges T h b a) q (columnWidth r q T.size) pr pq hr hq rfl
  have hj : Fintype.card (I × X) = r*q :=
    (Fintype.card_congr (finProdFinEquiv.symm.trans (rows.prodCongr xo)).symm).trans
      (Fintype.card_fin _)
  refine ⟨⟨_,he,?_⟩,hw.trans ?_⟩
  · unfold program
    dsimp only
    rw [(prepare_spec _ _ _ _ _ _ _).1]
    rfl
  · rw [hj]
    exact constantsBudget_le ts.length a.limit hr hq

open AddressBlocks DegreeCorrection TailProjection

set_option maxHeartbeats 1200000 in
theorem program_spec [Nonempty I] (k : ℕ) (hz : 2^(k+1) < T.size)
    (hgap : 256*Real.sqrt T.size*Nat.clog 2 (T.size+2) ≤ (2:ℝ)^(k+1))
    (ts : List (TranslationTerm I I G)) :
    letI := (binaryOps o edges T).group b
    ∀ (M : (Matrix I I (MonoidAlgebra Bit G))ˣ), IsPGroup 2 G →
    M.val.map (augmentation (E := G)) = 1 → ts.Perm (translationTerms M.val) →
    let f := layout o edges T h b I
    let j := Fintype.card (I × X)
    let z := 2^(k+1)
    let l := solveBudget j T.size z (lowSet T.size z).card
    let w := solveBudget j T.size z (highSet T.size z).card
    let size := Fintype.card ((I × X) × Binary T.size)
    let u := sparseCost M.val
    let D := reduce (I × X) (Binary T.size) (block f M.val)
    ∃ result, program o edges T h b rows xo k hz ts = some result ∧
    (∀ a : ℕ, D ^ (2 ^ a : ℕ) = 1 → Issued (result.1 a) (regularLine (M⁻¹).val)
      (correctionCost size u l (u.power size (2^a*z)) w)) ∧
    (∀ (B : Matrix (I × X) (I × X) Bit) (c : Cost) (p : TailImage (I × X)),
      D * B = 1 → Issued p B.mulVecLin c →
      let v : Cost := ⟨Fintype.card (Binary T.size)*c.gates,c.depth,Fintype.card (Binary T.size)*c.work⟩
      Issued (result.2 p) (regularLine (M⁻¹).val)
        (correctionCost size u l (((v.thenDo u size).power size z).thenDo v size) w)) := by
  let _ := (binaryOps o edges T).group b
  intro M hG hu ht
  let f := layout o edges T h b I
  let go := addressOrder T xo
  let order := finProdFinEquiv.symm.trans (rows.prodCongr go)
  let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
  let E : Subgroup G := by
    letI := o.group h
    exact (lower o edges T h b).ker
  have hq : Nat.card (G ⧸ E) = q :=
    (lower_size o edges T h b).trans ((Fintype.card_congr xo.symm).trans (Fintype.card_fin _))
  have ht2 : ∀ u : E, u^2 = 1 := lower_square o edges T h b
  have hp := fromColumns E order rows hG ht2 binarySquare M hu T.size k hz hgap
    f (layout_spec o edges T h b I) jo (WireOrder.numbered go).toVisitOrder ts ht
    (fun i => Multiplicative.ofAdd (Pi.single i (1:Bit))) (maskOrder T.size) (maskProduct T.size)
  rw [hq] at hp
  unfold program
  dsimp only
  rw [(prepare_spec _ _ _ _ _ _ _).1]
  exact hp.2

end QLDPCEncoding.AddressOps.Edge
