import QLDPCEncoding.BooleanLayers
import QLDPCEncoding.TannerMeasuredRecovery
import QLDPCEncoding.TannerParallelLocality

/-!
# Boolean circuits for parallel recovery

Each round emits two bits per face. Its formulas read the visible bits
on the overlap neighborhood and the previous readout bit at that face.
Initialization uses only the checks at the two incident patch grids.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

variable {A B G I : Type} [Group G] [Fintype A] [Fintype B] [Fintype G] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq G] [DecidableEq I]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

def checksAtVertex (checksAt : I → Vertex G) (v : Vertex G) : Finset I :=
  Finset.univ.filter fun i => checksAt i = v

private def initialInputs (checksAt : I → Vertex G) (side : Bool) (p : Face A B G) : Finset I :=
  checksAtVertex checksAt (faceVertex L R side false p) ∪
    checksAtVertex checksAt (faceVertex L R (side ^^ true) true p)

private theorem card_initialInputs_le (checksAt : I → Vertex G) (side : Bool) (p : Face A B G)
    (k : ℕ) (hchecks : ∀ v, (checksAtVertex checksAt v).card ≤ k) : (initialInputs L R checksAt side p).card ≤ 2 * k := by
  rw [two_mul]
  exact Finset.card_union_le _ _ |>.trans (Nat.add_le_add (hchecks _) (hchecks _))

private def roundInputs (p : Face A B G) : Finset (Bool × Face A B G) :=
  insert (true, p) ((parallelFaceInputs L R p).map ⟨fun q => (false, q), fun _ _ h => congrArg Prod.snd h⟩)

def parallelRoundInputBound (Δ : ℕ) : ℕ := 2 + 4 * (1 + 3 * Δ ^ 2) ^ 4 * Δ ^ 2

private theorem card_roundInputs_le (p : Face A B G) (hΔ : Fintype.card B = Fintype.card A) :
    (roundInputs L R p).card ≤ parallelRoundInputBound (Fintype.card A) := by
  have h := card_parallelFaceInputs_le L R p hΔ
  have hc := Finset.card_insert_le (true, p)
    ((parallelFaceInputs L R p).map ⟨fun q => (false, q), fun _ _ e => congrArg Prod.snd e⟩)
  rw [Finset.card_map] at hc
  unfold parallelRoundInputBound
  exact hc.trans (by omega)

private def stateOfPair (w : Bits (Face A B G) × Bits (Face A B G)) : Bits (Bool × Face A B G) :=
  fun p => if p.1 then w.2 p.2 else w.1 p.2

def measuredInitialState (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G)
    (side : Bool) (reported : Bits I) : Bits (Bool × Face A B G) :=
  let p := measuredClassPatches L R P checksAt reported side
  stateOfPair (p false + p true, p false)

private def roundState (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (s : Bits (Bool × Face A B G)) : Bits (Bool × Face A B G) :=
  let z := fun p => s (false, p)
  stateOfPair (parallelVisibleStep L R allowed z, (fun p => s (true, p)) + parallelReadoutStep L R allowed side z)

private theorem initialState_congr (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G)
    (side : Bool) (p : Bool × Face A B G) (x y : Bits I)
    (h : ∀ k ∈ initialInputs L R checksAt side p.2, x k = y k) :
    measuredInitialState L R P checksAt side x p = measuredInitialState L R P checksAt side y p := by
  have hp (j : Bool) : measuredClassPatches L R P checksAt x side j p.2 =
      measuredClassPatches L R P checksAt y side j p.2 := by
    let v := faceVertex L R (side ^^ j) j p.2
    have he := leastMeasuredPatch_congr L R P checksAt x y v (fun k hk => h k (by
      have hv : k ∈ checksAtVertex checksAt v := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      cases j
      · have hv' : k ∈ checksAtVertex checksAt (faceVertex L R side false p.2) := by simpa [v] using hv
        exact Finset.mem_union_left _ hv'
      · exact Finset.mem_union_right _ hv))
    unfold measuredClassPatches assemblePatches
    dsimp only
    exact congrFun he _
  rcases p with ⟨b, p⟩
  cases b <;> simp [measuredInitialState, stateOfPair, hp]

private theorem roundState_congr (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (p : Bool × Face A B G) (x y : Bits (Bool × Face A B G))
    (h : ∀ q ∈ roundInputs L R p.2, x q = y q) : roundState L R allowed side x p = roundState L R allowed side y p := by
  have hv (q : Face A B G) (hq : q ∈ parallelFaceInputs L R p.2) : x (false, q) = y (false, q) :=
    h _ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
  have hr : x (true, p.2) = y (true, p.2) := h _ (Finset.mem_insert_self _ _)
  rcases p with ⟨b, p⟩
  cases b with
  | false => exact parallelVisibleStep_congr L R allowed p _ _ hv
  | true =>
    change x (true, p) + parallelReadoutStep L R allowed side (fun q => x (false, q)) p =
      y (true, p) + parallelReadoutStep L R allowed side (fun q => y (false, q)) p
    rw [hr, parallelReadoutStep_congr L R allowed side p _ _ hv]

private def encodeLayer {S T : Type} (f : Bits S → Bits T) (x : S → Bool) : T → Bool :=
  bitBoolEquiv ∘ f (bitBoolEquiv.symm ∘ x)

private theorem encodeLayer_apply {S T : Type} (f : Bits S → Bits T) (x : Bits S) :
    encodeLayer f (bitBoolEquiv ∘ x) = bitBoolEquiv ∘ f x := by
  have he : bitBoolEquiv.symm ∘ (bitBoolEquiv ∘ x) = x := by funext i; exact bitBoolEquiv.symm_apply_apply (x i)
  simp only [encodeLayer, he]

private theorem encodeLayer_congr {S T : Type} (f : Bits S → Bits T) (deps : T → Finset S)
    (h : ∀ t x y, (∀ s ∈ deps t, x s = y s) → f x t = f y t) :
    ∀ t (x y : S → Bool), (∀ s ∈ deps t, x s = y s) → encodeLayer f x t = encodeLayer f y t := by
  intro t x y hxy
  apply congrArg bitBoolEquiv
  exact h t _ _ (fun p hp => congrArg bitBoolEquiv.symm (hxy p hp))

def measuredInitialLayer (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (side : Bool) :
    BooleanLayer I (Bool × Face A B G) :=
  BooleanLayer.ofLookup (encodeLayer (measuredInitialState L R P checksAt side)) (fun p => initialInputs L R checksAt side p.2)

theorem eval_measuredInitialLayer (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (side : Bool)
    (reported : Bits I) : (measuredInitialLayer L R P checksAt side).eval (bitBoolEquiv ∘ reported) =
      bitBoolEquiv ∘ measuredInitialState L R P checksAt side reported := by
  refine (BooleanLayer.eval_ofLookup _ _ (encodeLayer_congr _ _ (initialState_congr L R P checksAt side)) _).trans ?_
  exact encodeLayer_apply _ _

theorem measuredInitialLayer_size_le (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (side : Bool)
    (k : ℕ) (hchecks : ∀ v, (checksAtVertex checksAt v).card ≤ k) :
    (measuredInitialLayer L R P checksAt side).size ≤ 2 * Fintype.card (Face A B G) * (6 * 2 ^ (2 * k)) := by
  have h := BooleanLayer.size_ofLookup_le (encodeLayer (measuredInitialState L R P checksAt side))
    (fun p : Bool × Face A B G => initialInputs L R checksAt side p.2) (2 * k)
    (fun p => card_initialInputs_le L R checksAt side p.2 k hchecks)
  rwa [Fintype.card_prod, Fintype.card_bool] at h

/-- The circuit for the decoder at the manuscript's stopping round. -/
def measuredParallelCircuit (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (ρ lam : ℝ) :
    IteratedBooleanCircuit I (Bool × Face A B G) (Face A B G) where
  initial := measuredInitialLayer L R P checksAt side
  round := BooleanLayer.ofLookup (encodeLayer (roundState L R allowed side)) (fun p => roundInputs L R p.2)
  rounds := measuredParallelRounds (A := A) (B := B) (G := G) ρ lam
  output p := (true, p)

theorem eval_measuredParallelCircuit (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (ρ lam : ℝ) (reported : Bits I) :
    (measuredParallelCircuit L R allowed side P checksAt ρ lam).eval (bitBoolEquiv ∘ reported) =
      bitBoolEquiv ∘ measuredParallelCorrection L R allowed side P checksAt reported ρ lam := by
  let C := measuredParallelCircuit L R allowed side P checksAt ρ lam
  let patches := measuredClassPatches L R P checksAt reported side
  have hi : C.initial.eval (bitBoolEquiv ∘ reported) = bitBoolEquiv ∘ measuredInitialState L R P checksAt side reported :=
    eval_measuredInitialLayer L R P checksAt side reported
  have hr (s : Bits (Bool × Face A B G)) : C.round.eval (bitBoolEquiv ∘ s) = bitBoolEquiv ∘ roundState L R allowed side s := by
    refine (BooleanLayer.eval_ofLookup _ _ (encodeLayer_congr _ _ (roundState_congr L R allowed side)) _).trans ?_
    exact encodeLayer_apply _ _
  have hrun (j : ℕ) : (C.round.eval^[j]) (C.initial.eval (bitBoolEquiv ∘ reported)) =
      bitBoolEquiv ∘ stateOfPair (parallelRunFromPatches L R allowed side (patches false) (patches true) j) := by
    induction j with
    | zero => exact hi
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hr]
      rfl
  funext p
  change (C.round.eval^[C.rounds]) (C.initial.eval (bitBoolEquiv ∘ reported)) (true, p) = _
  rw [hrun]
  rfl

theorem measuredParallelCircuit_layer_depth (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (ρ lam : ℝ)
    (hΔ : Fintype.card B = Fintype.card A) (k : ℕ) (hchecks : ∀ v, (checksAtVertex checksAt v).card ≤ k) :
    let C := measuredParallelCircuit L R allowed side P checksAt ρ lam
    C.initial.depth ≤ 4 * k ∧ C.round.depth ≤ 2 * parallelRoundInputBound (Fintype.card A) := by
  have hi := BooleanLayer.depth_ofLookup_le (encodeLayer (measuredInitialState L R P checksAt side))
    (fun p : Bool × Face A B G => initialInputs L R checksAt side p.2) (2 * k)
    (fun p => card_initialInputs_le L R checksAt side p.2 k hchecks)
  refine ⟨?_, BooleanLayer.depth_ofLookup_le (encodeLayer (roundState L R allowed side)) _ _ (fun p => card_roundInputs_le L R p.2 hΔ)⟩
  rw [show 4 * k = 2 * (2 * k) by omega]
  exact hi

/-- At fixed local degree a round has linear size and constant depth.
The resulting size and depth bounds include the syndrome initialization. -/
theorem measuredParallelCircuit_bounds (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (ρ lam : ℝ)
    (hΔ : Fintype.card B = Fintype.card A) (k : ℕ) (hchecks : ∀ v, (checksAtVertex checksAt v).card ≤ k) :
    let C := measuredParallelCircuit L R allowed side P checksAt ρ lam
    let n := Fintype.card (Face A B G)
    let d := parallelRoundInputBound (Fintype.card A)
    C.size ≤ 2 * n * (6 * 2 ^ (2 * k) + C.rounds * (6 * 2 ^ d)) + n ∧
      C.depth ≤ 4 * k + C.rounds * (2 * d) := by
  dsimp only
  let C := measuredParallelCircuit L R allowed side P checksAt ρ lam
  let n := Fintype.card (Face A B G)
  let d := parallelRoundInputBound (Fintype.card A)
  have hr (p : Bool × Face A B G) : (roundInputs L R p.2).card ≤ d := card_roundInputs_le L R p.2 hΔ
  have his := measuredInitialLayer_size_le L R P checksAt side k hchecks
  have hrs := BooleanLayer.size_ofLookup_le (encodeLayer (roundState L R allowed side)) _ d hr
  obtain ⟨hid, hrd⟩ := measuredParallelCircuit_layer_depth L R allowed side P checksAt ρ lam hΔ k hchecks
  rw [Fintype.card_prod, Fintype.card_bool] at hrs
  refine ⟨?_, ?_⟩
  · change C.initial.size + C.rounds * C.round.size + n ≤ _
    calc
      _ ≤ 2 * n * (6 * 2 ^ (2 * k)) + C.rounds * (2 * n * (6 * 2 ^ d)) + n :=
        Nat.add_le_add_right (Nat.add_le_add his (Nat.mul_le_mul_left _ hrs)) _
      _ = _ := by ring
  · change C.initial.depth + C.rounds * C.round.depth ≤ _
    exact Nat.add_le_add hid (Nat.mul_le_mul_left _ hrd)

end

end QLDPCEncoding.Tanner
