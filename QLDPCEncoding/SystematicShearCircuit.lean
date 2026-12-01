import QLDPCEncoding.ParallelLineCircuit
import QLDPCEncoding.SystematicLine

/-!
# The systematic inverse shear on the code block

Each direction uses the original faces both for its data and for the
temporary work banks. The addressed action agrees with the systematic
line matrix on every word of the block.
-/

namespace QLDPCEncoding

noncomputable section

open CNOTProgram

theorem CNOT.run_embedLayers_equiv {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (layers : List (List (CNOT W))) (x : Bits V) :
    CNOT.run (CNOT.embedLayers e.toEmbedding layers).flatten x ∘ e =
      CNOT.run layers.flatten (x ∘ e) := by
  rw [CNOT.flatten_embedLayers]
  exact CNOT.run_embed e.toEmbedding layers.flatten x

private theorem exists_scheduledShear {I J B W G : Type} [Group G]
    [Fintype I] [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq J] [DecidableEq W]
    (pairs : PairedLabels B G) (place : B × (I ⊕ J) ≃ W) (banks : Bool × J ↪ I ⊕ J)
    (p : CNOTProgram I J) (V : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J)
    (hp : ∀ x y w, run p (x, y, w) = (x, y + M.symm (V x), w))
    (T : Module.End Bit (Bits W))
    (hT : ∀ (x : Bits W) b w, T x (place (b, w)) =
      updatedLine V M (fun u => x (place (b, u))) w) :
    ∃ layers : List (List (CNOT W)), CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = T ∧ layers.flatten.length = Fintype.card B * p.gateCount ∧
      layers.length = 2 * p.length := by
  classical
  let number := Fintype.equivFin B
  let _ : Fintype (pairs.pairRepresentatives number) := by
    unfold PairedLabels.pairRepresentatives
    infer_instance
  let pair := pairs.pairEquiv number
  let layers := lineSchedule pair banks p.emit
  refine ⟨CNOT.embedLayers place.toEmbedding layers,
    CNOT.embedLayers_valid _ (lineSchedule_valid pair banks p.emit_valid), ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    rw [CNOT.linearRun_apply]
    funext w
    obtain ⟨⟨b, u⟩, rfl⟩ := place.surjective w
    have he := congrFun (CNOT.run_embedLayers_equiv place layers x) (b, u)
    have hs := congrFun (run_lineSchedule_forward pair banks p V M hp (x ∘ place)) (b, u)
    exact he.trans (hs.trans (hT x b u).symm)
  · rw [CNOT.embedLayers_gateCount, lineSchedule_gateCount, emit_gateCount]
  · rw [CNOT.embedLayers_depth, lineSchedule_depth, emit_depth]

variable {A B C D G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

private def leftFaceLines : B × (A × G) ≃ Face A B G where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two batches of inverse addition implement the forward left shear with
only the original face wires. -/
theorem exists_leftShearCircuit (P : SystematicNativePivot L H) (R : PairedLabels B G)
    (hG : IsPGroup 2 G) (j : ℕ) (h : inversePeriodBound G (Fintype.card C) (2 ^ j)) :
    ∃ layers : List (List (CNOT (Face A B G))), CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = leftLine (regularLine P.shearUnit.val) ∧
      layers.flatten.length = Fintype.card B * (P.inverseProgram (2 ^ j)).gateCount ∧
      layers.length = 2 * (P.inverseProgram (2 ^ j)).length := by
  let place := ((Equiv.refl B).prodCongr P.splitWires).trans (leftFaceLines (G := G))
  apply exists_scheduledShear R place P.borrowBanks (P.inverseProgram (2 ^ j))
    (regularLine P.loadBlock) (regularLineUnit P.pivot) (P.run_inverseProgram hG j h)
  intro x b w
  exact congrFun (P.leftShear_split (fun q => x (q.1, b, q.2))) w

/-- The right regular implementation has the same counts as the left
regular inverse program for the same coefficient matrices. -/
theorem exists_rightShearCircuit (L : PairedLabels A G) (Q : SystematicNativePivot R.reverseTranslations J)
    (hG : IsPGroup 2 G) (j : ℕ) (h : inversePeriodBound G (Fintype.card D) (2 ^ j)) :
    ∃ layers : List (List (CNOT (Face A B G))), CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = rightLine (rightRegularLine Q.shearUnit.val) ∧
      layers.flatten.length = Fintype.card A * (Q.inverseProgram (2 ^ j)).gateCount ∧
      layers.length = 2 * (Q.inverseProgram (2 ^ j)).length := by
  let place := (Equiv.refl A).prodCongr Q.splitWires
  let p := rightTranslationInverseAdder Q.pivot Q.loadBlock (2 ^ j)
  have hp := run_rightTranslationInverseAdder Q.pivot Q.loadBlock hG j h
  have hT (x : Bits (Face A B G)) (a : A) (w : (↥Q.inputLabels × G) ⊕ (D × G)) :
      rightLine (rightRegularLine Q.shearUnit.val) x (place (a, w)) =
        updatedLine (rightRegularLine Q.loadBlock) (rightRegularLineUnit Q.pivot)
          (fun u => x (place (a, u))) w :=
    congrFun (Q.rightShear_split (fun q => x (a, q.1, q.2))) w
  obtain ⟨layers, hv, hr, hgates, hdepth⟩ := exists_scheduledShear L place Q.borrowBanks p
    (rightRegularLine Q.loadBlock) (rightRegularLineUnit Q.pivot) hp _ hT
  have hc := rightTranslationInverseAdder_same_cost Q.pivot Q.loadBlock (2 ^ j)
  exact ⟨layers, hv, hr, hgates.trans (congrArg _ hc.1), hdepth.trans (congrArg _ hc.2)⟩

end

end QLDPCEncoding
