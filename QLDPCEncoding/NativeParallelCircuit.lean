import QLDPCEncoding.NativeJointRecovery
import QLDPCEncoding.TannerParallelCircuit

/-!
# Bounded-fan-in circuits on native syndrome indices
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance

noncomputable section

variable {G : Type} [DecidableEq G]

theorem nativeCheckVertex_card_le {I J : Type} [Fintype I] [Fintype J] [Fintype G]
    (vertex : Bool × Face I J G → Vertex G) (hvertex : ∀ i, (vertex i).2 = (i.1, i.2.2.2)) (v : Vertex G) :
    (checksAtVertex vertex v).card ≤ Fintype.card I * Fintype.card J := by
  let fibers := checksAtVertex vertex v
  let label (i : fibers) : I × J := (i.val.2.1, i.val.2.2.1)
  have h (i : fibers) : vertex i.val = v := (Finset.mem_filter.mp i.property).2
  have hinj : Function.Injective label := by
    intro i j he
    have hv := congrArg Prod.snd ((h i).trans (h j).symm)
    rw [hvertex, hvertex] at hv
    apply Subtype.ext
    rcases i with ⟨⟨b, x, y, g⟩, hi⟩
    rcases j with ⟨⟨c, x', y', g'⟩, hj⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    rfl
  change fibers.card ≤ _
  rw [← Fintype.card_coe fibers, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective label hinj

variable {A B C D E F : Type} [Group G] [Fintype G] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

def nativeXParallelCircuit
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin))) (ρ lam : ℝ) :
    IteratedBooleanCircuit (Bool × Face E D G) (Bool × Face A B G) (Face A B G) :=
  measuredParallelCircuit L R allowed true (nativeZChecks L R H J KA) nativeZCheckVertex ρ lam

def nativeZParallelCircuit
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin))) (ρ lam : ℝ) :
    IteratedBooleanCircuit (Bool × Face C F G) (Bool × Face A B G) (Face A B G) :=
  measuredParallelCircuit L R allowed false (nativeXChecks L R H J KB) nativeXCheckVertex ρ lam

omit [DecidableEq C] in
theorem eval_nativeXParallelCircuit
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin))) (ρ lam : ℝ)
    (reported : Bits (Bool × Face E D G)) :
    (nativeXParallelCircuit L R H J KA allowed ρ lam).eval (bitBoolEquiv ∘ reported) =
      bitBoolEquiv ∘ nativeXParallelCorrection L R H J KA allowed reported ρ lam :=
  eval_measuredParallelCircuit L R allowed true (nativeZChecks L R H J KA) nativeZCheckVertex ρ lam reported

omit [DecidableEq D] in
theorem eval_nativeZParallelCircuit
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin))) (ρ lam : ℝ)
    (reported : Bits (Bool × Face C F G)) :
    (nativeZParallelCircuit L R H J KB allowed ρ lam).eval (bitBoolEquiv ∘ reported) =
      bitBoolEquiv ∘ nativeZParallelCorrection L R H J KB allowed reported ρ lam :=
  eval_measuredParallelCircuit L R allowed false (nativeXChecks L R H J KB) nativeXCheckVertex ρ lam reported

omit [DecidableEq C] in
theorem nativeXParallelCircuit_bounds
    (allowed : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin))) (ρ lam : ℝ)
    (hΔ : Fintype.card B = Fintype.card A) :
    let c := nativeXParallelCircuit L R H J KA allowed ρ lam
    let n := Fintype.card (Face A B G)
    let d := parallelRoundInputBound (Fintype.card A)
    let k := Fintype.card E * Fintype.card D
    c.size ≤ 2 * n * (6 * 2 ^ (2 * k) + c.rounds * (6 * 2 ^ d)) + n ∧
      c.depth ≤ 4 * k + c.rounds * (2 * d) :=
  measuredParallelCircuit_bounds L R allowed true (nativeZChecks L R H J KA) nativeZCheckVertex ρ lam hΔ _
    (nativeCheckVertex_card_le nativeZCheckVertex fun _ => rfl)

omit [DecidableEq D] in
theorem nativeZParallelCircuit_bounds
    (allowed : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin))) (ρ lam : ℝ)
    (hΔ : Fintype.card B = Fintype.card A) :
    let c := nativeZParallelCircuit L R H J KB allowed ρ lam
    let n := Fintype.card (Face A B G)
    let d := parallelRoundInputBound (Fintype.card A)
    let k := Fintype.card C * Fintype.card F
    c.size ≤ 2 * n * (6 * 2 ^ (2 * k) + c.rounds * (6 * 2 ^ d)) + n ∧
      c.depth ≤ 4 * k + c.rounds * (2 * d) :=
  measuredParallelCircuit_bounds L R allowed false (nativeXChecks L R H J KB) nativeXCheckVertex ρ lam hΔ _
    (nativeCheckVertex_card_le nativeXCheckVertex fun _ => rfl)

variable (xMoves : List (VertexMove (G := G) (parityCheckRowCode H.mulVecLin) (parityCheckKernelCode J.mulVecLin)))
  (zMoves : List (VertexMove (G := G) (parityCheckKernelCode H.mulVecLin) (parityCheckRowCode J.mulVecLin)))

def nativeJointParallelCircuit (ρ lam : ℝ) :
    IteratedBooleanCircuit ((Bool × Face E D G) ⊕ (Bool × Face C F G))
      ((Bool × Face A B G) ⊕ (Bool × Face A B G)) (Face A B G ⊕ Face A B G) :=
  (nativeXParallelCircuit L R H J KA xMoves ρ lam).parallel (nativeZParallelCircuit L R H J KB zMoves ρ lam)

theorem eval_nativeJointParallelCircuit (ρ lam : ℝ) (reported : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G))) :
    (nativeJointParallelCircuit L R H J KA KB xMoves zMoves ρ lam).eval (bitBoolEquiv ∘ reported) =
      Sum.elim (bitBoolEquiv ∘ nativeXParallelCorrection L R H J KA xMoves (fun p => reported (.inl p)) ρ lam)
        (bitBoolEquiv ∘ nativeZParallelCorrection L R H J KB zMoves (fun p => reported (.inr p)) ρ lam) := by
  funext key
  unfold nativeJointParallelCircuit
  cases key with
  | inl p =>
    rw [IteratedBooleanCircuit.eval_parallel_inl]
    exact congrFun (eval_nativeXParallelCircuit L R H J KA xMoves ρ lam (fun k => reported (.inl k))) p
  | inr p =>
    let x := nativeXParallelCircuit L R H J KA xMoves ρ lam
    let z := nativeZParallelCircuit L R H J KB zMoves ρ lam
    have hr : x.rounds = z.rounds := rfl
    rw [IteratedBooleanCircuit.eval_parallel_inr x z hr]
    exact congrFun (eval_nativeZParallelCircuit L R H J KB zMoves ρ lam (fun k => reported (.inr k))) p

theorem nativeParallelPauliCorrection_of_circuit (ρ lam : ℝ) (reported : Bits ((Bool × Face E D G) ⊕ (Bool × Face C F G))) :
    let output := (nativeJointParallelCircuit L R H J KA KB xMoves zMoves ρ lam).eval (bitBoolEquiv ∘ reported)
    pauliOfComponents (fun p => bitBoolEquiv.symm (output (.inl p))) (fun p => bitBoolEquiv.symm (output (.inr p))) =
      nativeParallelPauliCorrection L R H J KA KB xMoves zMoves reported ρ lam := by
  dsimp only
  rw [eval_nativeJointParallelCircuit]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply, nativeParallelPauliCorrection]

theorem nativeJointParallelCircuit_bounds (ρ lam : ℝ) (hΔ : Fintype.card B = Fintype.card A) :
    let c := nativeJointParallelCircuit L R H J KA KB xMoves zMoves ρ lam
    let n := Fintype.card (Face A B G)
    let d := parallelRoundInputBound (Fintype.card A)
    let k := max (Fintype.card E * Fintype.card D) (Fintype.card C * Fintype.card F)
    c.size ≤ 4 * n * (6 * 2 ^ (2 * k) + c.rounds * (6 * 2 ^ d)) + 2 * n ∧
      c.depth ≤ 4 * k + c.rounds * (2 * d) := by
  dsimp only
  let x := nativeXParallelCircuit L R H J KA xMoves ρ lam
  let z := nativeZParallelCircuit L R H J KB zMoves ρ lam
  let n := Fintype.card (Face A B G)
  let d := parallelRoundInputBound (Fintype.card A)
  let k := max (Fintype.card E * Fintype.card D) (Fintype.card C * Fintype.card F)
  have hx (v : Vertex G) : (checksAtVertex (nativeZCheckVertex (E := E) (D := D)) v).card ≤ k :=
    (nativeCheckVertex_card_le nativeZCheckVertex (fun _ => rfl) v).trans (le_max_left _ _)
  have hz (v : Vertex G) : (checksAtVertex (nativeXCheckVertex (C := C) (F := F)) v).card ≤ k :=
    (nativeCheckVertex_card_le nativeXCheckVertex (fun _ => rfl) v).trans (le_max_right _ _)
  obtain ⟨hxs, _⟩ := measuredParallelCircuit_bounds L R xMoves true (nativeZChecks L R H J KA) nativeZCheckVertex ρ lam hΔ k hx
  obtain ⟨hzs, _⟩ := measuredParallelCircuit_bounds L R zMoves false (nativeXChecks L R H J KB) nativeXCheckVertex ρ lam hΔ k hz
  obtain ⟨hxi, hxr⟩ := measuredParallelCircuit_layer_depth L R xMoves true (nativeZChecks L R H J KA) nativeZCheckVertex ρ lam hΔ k hx
  obtain ⟨hzi, hzr⟩ := measuredParallelCircuit_layer_depth L R zMoves false (nativeXChecks L R H J KB) nativeXCheckVertex ρ lam hΔ k hz
  refine ⟨?_, IteratedBooleanCircuit.depth_parallel_le x z (4 * k) (2 * d) hxi hzi hxr hzr⟩
  change (x.parallel z).size ≤ 4 * n * (6 * 2 ^ (2 * k) + x.rounds * (6 * 2 ^ d)) + 2 * n
  rw [IteratedBooleanCircuit.size_parallel x z rfl]
  let w := 2 * n * (6 * 2 ^ (2 * k) + x.rounds * (6 * 2 ^ d)) + n
  calc
    _ ≤ w + w := Nat.add_le_add hxs hzs
    _ = _ := by dsimp only [w]; ring

/-- The stopping-round constant depends on the local degree and the
recovery margin, uniformly over the physical block length. -/
theorem parallelCircuitRounds_le_log (Δ : ℕ) (hΔ : 1 ≤ Δ) {ρ lam : ℝ}
    (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hγ : 0 < spectralMargin (ρ / 2) lam) :
    let q := 1 - parallelStepFactor (ρ / 2) Δ lam (1 + 3 * (Δ : ℝ) ^ 2)
    ∃ c : ℕ, ∀ n : ℕ, parallelStoppingRounds q n ≤ c * (Nat.log 2 n + 2) := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hH : (1 : ℝ) ≤ 1 + 3 * (Δ : ℝ) ^ 2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨hpos, hlt⟩ := parallelStepFactor_bounds (half_pos hρ) hΔ' hH hlam hγ
  exact parallelStoppingRounds_le_log (sub_nonneg.mpr hlt.le) (sub_lt_self 1 hpos)

end

end QLDPCEncoding.Tanner
