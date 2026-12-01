import QLDPCEncoding.LocalDescent
import QLDPCEncoding.TannerImprovement
import QLDPCEncoding.TannerMoves
import QEC.Coding.ExpanderCodes.LocallyMinimalDistance

/-!
# Sequential recovery from the two reported class patches

The correction uses the reported patches and a fixed order of admissible
moves. The hidden line assignment certifies its reduced residual weight.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.QuantumTanner

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G)
  {CA : LinearCode Bit A} {CB : LinearCode Bit B}

private theorem run_add_constant {F Move : Type*} [Fintype F] (patch : Move → Bits F)
    (moves : List Move) (u c : Bits F) :
    LocalDescent.run patch moves (u + c) = LocalDescent.run patch moves u + c := by
  induction moves generalizing u with
  | nil => rfl
  | cons m moves ih =>
    change LocalDescent.run patch moves ((u + c) + patch m) = LocalDescent.run patch moves (u + patch m) + c
    rw [add_right_comm u c, ih]

private theorem fold_moves_spec (moves : List (VertexMove (G := G) CA CB)) (side : Bool)
    (h : LineWords A B G) (hc : h.RespectsCodes CA CB) :
    let h' := moves.foldl (fun h m => h.applyMove L R m) h
    h'.RespectsCodes CA CB ∧
      h'.activeEdges.card ≤ h.activeEdges.card + (Fintype.card A + Fintype.card B) * moves.length ∧
      h'.faceParity L R = LocalDescent.run (fun m => m.effect L R) moves (h.faceParity L R) ∧
      h'.wordOnColor L R side = LocalDescent.run (fun m => m.readout L R side) moves (h.wordOnColor L R side) := by
  induction moves generalizing h with
  | nil => simp [LocalDescent.run, hc]
  | cons m moves ih =>
    obtain ⟨hcode, hcount, hpar, hread⟩ := ih (h.applyMove L R m) (h.applyMove_respectsCodes L R m hc)
    refine ⟨hcode, ?_, ?_, ?_⟩
    · simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      have hstep := h.applyMove_activeEdges_card_le L R m
      have htotal := hcount.trans (Nat.add_le_add hstep (Nat.le_refl _))
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htotal
    · simpa only [LocalDescent.run, List.foldl_cons, h.applyMove_faceParity L R m] using hpar
    · simpa only [LocalDescent.run, List.foldl_cons, h.applyMove_wordOnColor L R m side] using hread

/-- A deterministic correction from the two visible class patches. -/
def sequentialCorrection (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (p₀ p₁ : Bits (Face A B G)) : Bits (Face A B G) :=
  let moves := LocalDescent.descend (fun m => m.effect L R) allowed (p₀ + p₁)
  LocalDescent.run (fun m => m.readout L R side) moves p₀

theorem cosetWeight_le_of_readout (h : LineWords A B G) (side : Bool) (residual b : Bits (Face A B G))
    {S : Submodule Bit (Bits (Face A B G))} (hΔ : Fintype.card B = Fintype.card A)
    (hs : residual + (h.wordOnColor L R side + b) ∈ S) :
    (cosetWeight HammingWeight S.toAddSubgroup residual : ℝ) ≤
      (HammingWeight b : ℝ) + (Fintype.card A : ℝ) * h.activeEdges.card := by
  let rep := h.wordOnColor L R side + b
  have hrep : cosetWeight HammingWeight S.toAddSubgroup residual ≤ HammingWeight rep := by
    apply Nat.sInf_le
    refine ⟨residual + rep, hs, ?_⟩
    rw [← add_assoc, binary_add_self, zero_add]
  have hrep' : (cosetWeight HammingWeight S.toAddSubgroup residual : ℝ) ≤ HammingWeight rep := by exact_mod_cast hrep
  have ht : (HammingWeight rep : ℝ) ≤ (HammingWeight b : ℝ) + HammingWeight (h.wordOnColor L R side) := by
    exact_mod_cast (by
      rw [add_comm]
      exact HammingWeight_add_le (h.wordOnColor L R side) b :
      HammingWeight rep ≤ HammingWeight b + HammingWeight (h.wordOnColor L R side))
  exact hrep'.trans (ht.trans (add_le_add le_rfl (h.weight_wordOnColor_le L R side hΔ)))

variable [Nonempty A] [Nonempty B]

/-- Any stopped sequence within the move budget has the same residual bound. -/
theorem correctionFromMoves_residual (moves : List (VertexMove (G := G) CA CB))
    (side : Bool) (e p₀ p₁ b₀ b₁ : Bits (Face A B G)) (h₀ : LineWords A B G)
    {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ} {t : ℕ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S)
    (hcodes : h₀.RespectsCodes CA CB) (hinit_read : h₀.wordOnColor L R side = e + p₀ + b₀)
    (hinit_parity : h₀.faceParity L R + (b₀ + b₁) = p₀ + p₁)
    (hbudget : (h₀.activeEdges.card : ℝ) + 2 * (Fintype.card A : ℝ) * HammingWeight (p₀ + p₁) ≤
      spectralMargin (ρ / 2) lam * Fintype.card G / (2 * quadraticCoefficient (ρ / 2) (Fintype.card A)))
    (hnoise : (HammingWeight (b₀ + b₁) : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 * t)
    (hb₀ : (HammingWeight b₀ : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 * t)
    (hlenNat : moves.length ≤ HammingWeight (p₀ + p₁))
    (hI : improvingVertices L R CA CB (LocalDescent.run (fun m => m.effect L R) moves (p₀ + p₁)) = ∅) :
    (cosetWeight HammingWeight S.toAddSubgroup (e + LocalDescent.run (fun m => m.readout L R side) moves p₀) : ℝ) ≤
      (Fintype.card A : ℝ) ^ 2 * (1 + 2 * (4 * (ρ / 2) + 8) / spectralMargin (ρ / 2) lam) * t := by
  let effect (m : VertexMove (G := G) CA CB) := m.effect L R
  let readout (m : VertexMove (G := G) CA CB) := m.readout L R side
  let z₀ := p₀ + p₁
  let z := LocalDescent.run effect moves z₀
  let correction := LocalDescent.run readout moves p₀
  let hEnd := moves.foldl (fun h m => h.applyMove L R m) h₀
  let Δ : ℝ := Fintype.card A
  have hΔpos : 0 < Δ := by dsimp only [Δ]; exact_mod_cast Fintype.card_pos
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ha : 0 < ρ / 2 := by positivity
  obtain ⟨hend, hcount, hpar, hread⟩ := fold_moves_spec L R moves side h₀ hcodes
  have hz : z = hEnd.faceParity L R + (b₀ + b₁) := by
    change LocalDescent.run effect moves (p₀ + p₁) = _
    rw [← hinit_parity, run_add_constant, ← hpar]
  have hread_end : hEnd.wordOnColor L R side = e + correction + b₀ := by
    change hEnd.wordOnColor L R side = e + LocalDescent.run readout moves p₀ + b₀
    rw [hread, hinit_read, run_add_constant, add_comm e p₀, run_add_constant]
    rw [add_comm (LocalDescent.run readout moves p₀) e]
  have hinit : hEnd.RepresentsCoset L R CA CB S side (hEnd.wordOnColor L R side) (hEnd.faceParity L R) := by
    refine ⟨hend, fun _ => rfl, ?_⟩
    rw [binary_add_self]
    exact S.zero_mem
  obtain ⟨h, hh, hlocal, hsize⟩ := LineWords.exists_locallyMinimal_coset L R hEnd hinit hstab
  have hpar_min : h.faceParity L R = hEnd.faceParity L R := funext hh.2.1
  change improvingVertices L R CA CB z = ∅ at hI
  have hlen : (moves.length : ℝ) ≤ HammingWeight z₀ := by exact_mod_cast hlenNat
  have hcount_real : (hEnd.activeEdges.card : ℝ) ≤ h₀.activeEdges.card + 2 * Δ * moves.length := by
    have h' : (hEnd.activeEdges.card : ℝ) ≤ h₀.activeEdges.card +
        ((Fintype.card A : ℝ) + Fintype.card B) * moves.length := by exact_mod_cast hcount
    simpa only [Δ, hΔ, ← two_mul] using h'
  have hN : (h.activeEdges.card : ℝ) ≤ spectralMargin (ρ / 2) lam * Fintype.card G /
      (2 * quadraticCoefficient (ρ / 2) Δ) := by
    have hsize' : (h.activeEdges.card : ℝ) ≤ hEnd.activeEdges.card := by exact_mod_cast hsize
    refine hsize'.trans (hcount_real.trans ((add_le_add le_rfl ?_).trans hbudget))
    exact mul_le_mul_of_nonneg_left hlen (by positivity)
  have hstop := h.locallyMinimal_improvement_incidence L R (b₀ + b₁) hh.1 hlocal he hΔ hρ hlam hL hR
  dsimp only at hstop
  simp only [hpar_min, ← hz, hI, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hstop
  let residual := e + correction
  have hs : residual + (h.wordOnColor L R side + b₀) ∈ S := by
    have hc := hh.2.2
    rw [hread_end] at hc
    simpa only [residual, add_assoc, add_comm, add_left_comm] using hc
  have hres := (cosetWeight_le_of_readout L R h side residual b₀ hΔ hs).trans (add_le_add hb₀ le_rfl)
  exact sequential_residual_bound hΔpos hγ hg (by unfold quadraticCoefficient; positivity)
    (by positivity) (by positivity) hN hstop hnoise hres

/-- The sequential residual bound from the initial hidden assignment and
the face words on the corrupted grids. -/
theorem sequentialCorrection_residual (allowed : List (VertexMove (G := G) CA CB)) (hwhole : ∀ m, m ∈ allowed)
    (side : Bool) (e p₀ p₁ b₀ b₁ : Bits (Face A B G)) (h₀ : LineWords A B G)
    {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ} {t : ℕ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S)
    (hcodes : h₀.RespectsCodes CA CB) (hinit_read : h₀.wordOnColor L R side = e + p₀ + b₀)
    (hinit_parity : h₀.faceParity L R + (b₀ + b₁) = p₀ + p₁)
    (hbudget : (h₀.activeEdges.card : ℝ) + 2 * (Fintype.card A : ℝ) * HammingWeight (p₀ + p₁) ≤
      spectralMargin (ρ / 2) lam * Fintype.card G / (2 * quadraticCoefficient (ρ / 2) (Fintype.card A)))
    (hnoise : (HammingWeight (b₀ + b₁) : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 * t)
    (hb₀ : (HammingWeight b₀ : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 * t) :
    (cosetWeight HammingWeight S.toAddSubgroup (e + sequentialCorrection L R allowed side p₀ p₁) : ℝ) ≤
      (Fintype.card A : ℝ) ^ 2 * (1 + 2 * (4 * (ρ / 2) + 8) / spectralMargin (ρ / 2) lam) * t := by
  let effect (m : VertexMove (G := G) CA CB) := m.effect L R
  let z₀ := p₀ + p₁
  let moves := LocalDescent.descend effect allowed z₀
  obtain ⟨_, hsteps, hstopped⟩ := LocalDescent.descend_spec effect allowed z₀
  have hlen : moves.length ≤ HammingWeight z₀ := (Nat.le_add_right _ _).trans hsteps
  have hI : improvingVertices L R CA CB (LocalDescent.run effect moves z₀) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨w, hw, hi⟩ := (mem_improvingVertices L R).mp hv
    obtain ⟨m, _, hmove⟩ := VertexMove.exists_effect_at L R v hw
    exact (not_lt_of_ge (hstopped m (hwhole m))) (by simpa only [effect, hmove] using hi)
  exact correctionFromMoves_residual L R moves side e p₀ p₁ b₀ b₁ h₀ hΔ hρ hlam hL hR he hγ hstab hcodes
    hinit_read hinit_parity hbudget hnoise hb₀ hlen hI

end

end QLDPCEncoding.Tanner
