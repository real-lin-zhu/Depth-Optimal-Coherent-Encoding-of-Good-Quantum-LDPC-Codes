import QLDPCEncoding.ParallelRoundCount
import QLDPCEncoding.TannerMeasuredPatches
import QLDPCEncoding.TannerParallelRecovery
import QLDPCEncoding.TannerWorklist

/-!
# Sequential recovery from one noisy syndrome

The least reported patches initialize the visible mismatch. The component
budget applies to a minimum stabilizer-coset error representative and the
Hamming weight of the reported syndrome error.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.QuantumTanner

noncomputable section

variable {A B G I : Type} [Group G] [Fintype A] [Fintype B] [Fintype G] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

private theorem cosetWeight_add_stabilizer (S : Submodule Bit (Bits (Face A B G)))
    (e : Bits (Face A B G)) {c : Bits (Face A B G)} (hc : c ∈ S) :
    cosetWeight HammingWeight S.toAddSubgroup (e + c) = cosetWeight HammingWeight S.toAddSubgroup e := by
  unfold cosetWeight
  congr 1
  ext k
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨c + b, S.add_mem hc hb, by simpa only [add_assoc] using h⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨c + b, S.add_mem hc hb, ?_⟩
    rw [add_assoc e c, ← add_assoc c c b, binary_add_self, zero_add]
    exact h

variable [Nonempty A]

private theorem exists_measuredRecoveryData (side : Bool) (P : Bits (Face A B G) →ₗ[Bit] Bits I)
    (checksAt : I → Vertex G) (reported : Bits I) (e : Bits (Face A B G))
    {S : Submodule Bit (Bits (Face A B G))} {ρ : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (he : HasProductExpansion CA CB (ρ * Fintype.card A))
    (hP : Function.Surjective P) (hzero : S ≤ LinearMap.ker P)
    (hloc : ∀ u k, P (extendCorner L R (checksAt k) (restrictCorner L R (checksAt k) u)) k = P u k)
    (hlocal : ∀ u v, vertexColor v = side → (∀ k, checksAt k = v → P u k = 0) →
      restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier) :
    let Δ : ℝ := Fintype.card A
    let t := HammingWeight (reported + P e)
    let w := cosetWeight HammingWeight S.toAddSubgroup e
    let p := measuredClassPatches L R P checksAt reported side
    ∃ (x : Bits (Face A B G)) (b : Bool → Bits (Face A B G)) (h₀ : LineWords A B G),
      (∀ r, cosetWeight HammingWeight S.toAddSubgroup (x + r) = cosetWeight HammingWeight S.toAddSubgroup (e + r)) ∧
      h₀.RespectsCodes CA CB ∧ h₀.wordOnColor L R side = x + p false + b false ∧
      h₀.faceParity L R + (b false + b true) = p false + p true ∧
      (h₀.activeEdges.card : ℝ) + 2 * Δ * HammingWeight (p false + p true) ≤
        (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ∧
      (HammingWeight (b false + b true) : ℝ) ≤ Δ ^ 2 * t ∧ (HammingWeight (b false) : ℝ) ≤ Δ ^ 2 * t := by
  obtain ⟨c, hc, hw⟩ := exists_minimal_coset_representative HammingWeight S.toAddSubgroup e
  let x := e + c
  have hx : P x = P e := by dsimp only [x]; rw [map_add, LinearMap.mem_ker.mp (hzero hc), add_zero]
  have hw' : HammingWeight x = cosetWeight HammingWeight S.toAddSubgroup e := hw
  obtain ⟨b, h₀, hcodes, hread, hpar, hinit, hmass⟩ :=
    exists_initial_of_measuredPatches L R P checksAt reported side x hΔ hρ he hP hloc hlocal
  rw [hx, hw'] at hinit
  rw [hx] at hmass
  refine ⟨x, b, h₀, ?_, hcodes, hread, hpar, hinit, ?_, (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hmass⟩
  · intro r
    rw [show x + r = (e + r) + c by dsimp only [x]; abel, cosetWeight_add_stabilizer S (e + r) hc]
  · have h : (HammingWeight (b false + b true) : ℝ) ≤ (HammingWeight (b false) : ℝ) + HammingWeight (b true) := by
      exact_mod_cast HammingWeight_add_le (b false) (b true)
    exact h.trans hmass

/-- The reported syndrome and an ordering of all permitted moves determine
the correction. -/
def measuredSequentialCorrection (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (reported : Bits I) : Bits (Face A B G) :=
  let patches := measuredClassPatches L R P checksAt reported side
  sequentialCorrection L R allowed side (patches false) (patches true)

variable [Nonempty B]

/-- The finite sequential guarantee for a localized check system, using
the manuscript's reduced weight, noise budget and residual coefficient. -/
theorem measuredSequentialCorrection_residual (allowed : List (VertexMove (G := G) CA CB))
    (hwhole : ∀ m, m ∈ allowed) (side : Bool) (P : Bits (Face A B G) →ₗ[Bit] Bits I)
    (checksAt : I → Vertex G) (reported : Bits I) (e : Bits (Face A B G))
    {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hP : Function.Surjective P) (hzero : S ≤ LinearMap.ker P)
    (hloc : ∀ x k, P (extendCorner L R (checksAt k) (restrictCorner L R (checksAt k) x)) k = P x k)
    (hlocal : ∀ u v, vertexColor v = side → (∀ k, checksAt k = v → P u k = 0) →
      restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + P e)
    let w := cosetWeight HammingWeight S.toAddSubgroup e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S.toAddSubgroup (e + measuredSequentialCorrection L R allowed side P checksAt reported) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t := by
  dsimp only
  intro hbudget
  obtain ⟨x, b, h₀, hshift, hcodes, hread, hpar, hinit, hnoise, hb₀⟩ :=
    exists_measuredRecoveryData L R side P checksAt reported e hΔ hρ he hP hzero hloc hlocal
  let patches := measuredClassPatches L R P checksAt reported side
  let correction := measuredSequentialCorrection L R allowed side P checksAt reported
  have hres := sequentialCorrection_residual L R allowed hwhole side x (patches false) (patches true)
    (b false) (b true) h₀ hΔ hρ hlam hL hR he hγ hstab hcodes hread hpar (hinit.trans hbudget) hnoise hb₀
  change (cosetWeight HammingWeight S.toAddSubgroup (x + correction) : ℝ) ≤ _ at hres
  rwa [hshift correction] at hres

def measuredWorklistCorrection (order : List (LocalMove CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (reported : Bits I) : Bits (Face A B G) :=
  let p := measuredClassPatches L R P checksAt reported side
  worklistCorrection L R order side (p false) (p true)

/-- The indexed worklist has the same reduced-weight guarantee from the
reported syndrome. -/
theorem measuredWorklistCorrection_residual (order : List (LocalMove CA CB))
    (hwhole : ∀ m, m ∈ order) (side : Bool) (P : Bits (Face A B G) →ₗ[Bit] Bits I)
    (checksAt : I → Vertex G) (reported : Bits I) (e : Bits (Face A B G))
    {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hP : Function.Surjective P) (hzero : S ≤ LinearMap.ker P)
    (hloc : ∀ x k, P (extendCorner L R (checksAt k) (restrictCorner L R (checksAt k) x)) k = P x k)
    (hlocal : ∀ u v, vertexColor v = side → (∀ k, checksAt k = v → P u k = 0) →
      restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + P e)
    let w := cosetWeight HammingWeight S.toAddSubgroup e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S.toAddSubgroup (e + measuredWorklistCorrection L R order side P checksAt reported) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * (4 * a + 8) / spectralMargin a lam) * t := by
  dsimp only
  intro hbudget
  obtain ⟨x, b, h₀, hshift, hcodes, hread, hpar, hinit, hnoise, hb₀⟩ :=
    exists_measuredRecoveryData L R side P checksAt reported e hΔ hρ he hP hzero hloc hlocal
  let p := measuredClassPatches L R P checksAt reported side
  let z := p false + p true
  let todo : List (Vertex G) := Finset.univ.toList
  let moves := (descendWorklist L R order z todo).moves
  let correction := measuredWorklistCorrection L R order side P checksAt reported
  obtain ⟨hsteps, hI, _⟩ := descendWorklist_spec L R order hwhole z todo
    (fun v _ => Finset.mem_toList.mpr (Finset.mem_univ v)) hΔ
  have hlen : moves.length ≤ HammingWeight z := (Nat.le_add_right _ _).trans hsteps
  have hres := correctionFromMoves_residual L R moves side x (p false) (p true) (b false) (b true)
    h₀ hΔ hρ hlam hL hR he hγ hstab hcodes hread hpar (hinit.trans hbudget) hnoise hb₀ hlen hI
  change (cosetWeight HammingWeight S.toAddSubgroup (x + correction) : ℝ) ≤ _ at hres
  rwa [hshift correction] at hres

def measuredParallelRounds (ρ lam : ℝ) : ℕ :=
  parallelStoppingRounds (1 - parallelStepFactor (ρ / 2) (Fintype.card A) lam (1 + 3 * (Fintype.card A : ℝ) ^ 2))
    (Fintype.card (Face A B G))

def measuredParallelCorrection (allowed : List (VertexMove (G := G) CA CB)) (side : Bool)
    (P : Bits (Face A B G) →ₗ[Bit] Bits I) (checksAt : I → Vertex G) (reported : Bits I) (ρ lam : ℝ) : Bits (Face A B G) :=
  let p := measuredClassPatches L R P checksAt reported side
  (parallelRunFromPatches L R allowed side (p false) (p true) (measuredParallelRounds (A := A) (B := B) (G := G) ρ lam)).2

/-- The parallel correction from the measured syndrome has the manuscript's
residual bound at the first sufficient round. -/
theorem measuredParallelCorrection_residual (allowed : List (VertexMove (G := G) CA CB))
    (hwhole : ∀ m, m ∈ allowed) (side : Bool) (P : Bits (Face A B G) →ₗ[Bit] Bits I)
    (checksAt : I → Vertex G) (reported : Bits I) (e : Bits (Face A B G))
    {S : Submodule Bit (Bits (Face A B G))} {ρ lam : ℝ}
    (hΔ : Fintype.card B = Fintype.card A) (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hL : WalkNormBound (leftSteps L) lam) (hR : WalkNormBound (rightSteps R) lam)
    (he : HasProductExpansion CA CB (ρ * Fintype.card A)) (hγ : 0 < spectralMargin (ρ / 2) lam)
    (hP : Function.Surjective P) (hzero : S ≤ LinearMap.ker P)
    (hloc : ∀ x k, P (extendCorner L R (checksAt k) (restrictCorner L R (checksAt k) x)) k = P x k)
    (hlocal : ∀ u v, vertexColor v = side → (∀ k, checksAt k = v → P u k = 0) →
      restrictCorner L R v u ∈ (dualTensorCode CA CB).carrier)
    (hstab : ∀ v, vertexColor v ≠ side → ∀ w ∈ (tensorCode CA CB).carrier, extendCorner L R v w ∈ S) :
    let Δ : ℝ := Fintype.card A
    let a := ρ / 2
    let t := HammingWeight (reported + P e)
    let w := cosetWeight HammingWeight S.toAddSubgroup e
    (4 / (ρ * Δ) + 4 * Δ) * w + 2 * Δ ^ 3 * t ≤ spectralMargin a lam * Fintype.card G / (2 * quadraticCoefficient a Δ) →
    (cosetWeight HammingWeight S.toAddSubgroup (e + measuredParallelCorrection L R allowed side P checksAt reported ρ lam) : ℝ) ≤
      Δ ^ 2 * (1 + 2 * ((4 * ρ + 8) * (parallelNoiseFactor a lam + 2)) / spectralMargin ρ lam) * t := by
  dsimp only
  intro hbudget
  obtain ⟨x, b, h₀, hshift, hcodes, hread, hpar, hinit, hnoise, hb₀⟩ :=
    exists_measuredRecoveryData L R side P checksAt reported e hΔ hρ he hP hzero hloc hlocal
  let p := measuredClassPatches L R P checksAt reported side
  let correction := measuredParallelCorrection L R allowed side P checksAt reported ρ lam
  let j := measuredParallelRounds (A := A) (B := B) (G := G) ρ lam
  let Δ : ℝ := Fintype.card A
  have hΔone : 1 ≤ Δ := by dsimp only [Δ]; exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card A)
  have hHone : 1 ≤ 1 + 3 * Δ ^ 2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨hpos, hlt⟩ := parallelStepFactor_bounds (half_pos hρ) hΔone hHone hlam hγ
  have hj := parallelStoppingRounds_spec (sub_nonneg.mpr hlt.le) (sub_lt_self 1 hpos) (Fintype.card (Face A B G))
  have hres := parallelCorrection_residual L R allowed hwhole side x (p false) (p true) (b false) (b false + b true)
    h₀ hΔ hρ hlam hL hR he hγ hstab hcodes hread hpar (hinit.trans hbudget) hnoise hb₀ j hj
  change (cosetWeight HammingWeight S.toAddSubgroup (x + correction) : ℝ) ≤ _ at hres
  rwa [hshift correction] at hres

end

end QLDPCEncoding.Tanner
