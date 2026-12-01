import QLDPCEncoding.CorrectablePauliBall
import QLDPCEncoding.FiniteRayProjector
import QLDPCEncoding.GibbsInputPurification
import QLDPCEncoding.NativeThermalEnergy

/-!
# A physical projector for the correctable Pauli ball

For a fixed pure ground vector, each correctable class supplies one ray
in its literal syndrome sector. The Gibbs state assigns at most the
inverse logical multiplicity to the sum of these rays.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I]
  [Fintype κZ] [Fintype κX] [DecidableEq κZ] [DecidableEq κX]
variable (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
variable (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode P)
local notation "Ω" => CSSPauliCoset SX SZ
local notation "Reg" => Qubit.QubitRegister I
local notation "Syn" => Bits (κZ ⊕ κX)

abbrev SmallPauliClasses (r : ℕ) := {e : Ω // cssCosetWeight SX SZ e ≤ r}

local instance correctableBallClassFintype (r : ℕ) : Fintype (SmallPauliClasses P Q r) := Fintype.ofFinite _

private def minimalPauliPair (e : Ω) : Bits I × Bits I := Classical.choose (exists_minimumPauliRepresentative SX SZ e)

def minimalClassPauli (e : Ω) : Binary I := pauliOfComponents (minimalPauliPair P Q e).1 (minimalPauliPair P Q e).2

theorem minimalClassPauli_mkQ (e : Ω) :
    ((SX).prod SZ).mkQ ((minimalClassPauli P Q e).vector.xPart, (minimalClassPauli P Q e).vector.zPart) = e :=
  (Classical.choose_spec (exists_minimumPauliRepresentative SX SZ e)).1

theorem minimalClassPauli_syndrome (e : Ω) :
    stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) (minimalClassPauli P Q e) = cssCosetSyndrome P Q horth e := by
  let p := minimalPauliPair P Q e
  have hm := (Classical.choose_spec (exists_minimumPauliRepresentative SX SZ e)).1
  have hs : cssCosetSyndrome P Q horth (((SX).prod SZ).mkQ p) = Sum.elim (P p.1) (Q p.2) := by
    cases p
    rfl
  calc
    _ = Sum.elim (P p.1) (Q p.2) := binaryCSSSyndrome_eq_classicalSyndromes P Q horth _
    _ = cssCosetSyndrome P Q horth (((SX).prod SZ).mkQ p) := hs.symm
    _ = _ := congrArg (cssCosetSyndrome P Q horth) hm

def correctableBallRay (ψ : Reg) (e : Ω) : Reg := toHermitianQubitOperator (minimalClassPauli P Q e) ψ

theorem correctableBallRay_in_sector (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (e : Ω) :
    projector P Q horth (cssCosetSyndrome P Q horth e) (correctableBallRay P Q ψ e) = correctableBallRay P Q ψ e := by
  let E := minimalClassPauli P Q e
  have h := pauli_mul_projector_add P Q horth E 0
  have hs : stabilizerSyndrome (binaryCSSParityCheckGenerators P Q) E = cssCosetSyndrome P Q horth e :=
    minimalClassPauli_syndrome P Q horth e
  rw [zero_add, hs] at h
  exact (show toHermitianQubitOperator E (projector P Q horth 0 ψ) = _ from DFunLike.congr_fun h ψ).symm.trans
    (congrArg (toHermitianQubitOperator E) hψ)

theorem correctableBallRay_normalized (ψ : Reg) (hn : inner ℂ ψ ψ = 1) (e : Ω) :
    inner ℂ (correctableBallRay P Q ψ e) (correctableBallRay P Q ψ e) = 1 := by
  rw [correctableBallRay, ← LinearMap.adjoint_inner_right, adjoint_toHermitianQubitOperator_eq_self,
    ← Module.End.mul_apply, toHermitianQubitOperator_square, Module.End.one_apply, hn]

theorem correctableBallRays_orthonormal {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1) :
    Orthonormal ℂ (fun e : SmallPauliClasses P Q r => correctableBallRay P Q ψ e.val) := by
  classical
  rw [orthonormal_iff_ite]
  intro e f
  by_cases he : e = f
  · subst f
    rw [if_pos rfl]
    exact correctableBallRay_normalized P Q ψ hn e.val
  rw [if_neg he]
  let s := cssCosetSyndrome P Q horth e.val
  let t := cssCosetSyndrome P Q horth f.val
  have hst : s ≠ t := fun h => he (Subtype.ext (cssCosetSyndrome_injOn_smallWeight P Q horth hd hr e.property f.property h))
  let x := correctableBallRay P Q ψ e.val
  let y := correctableBallRay P Q ψ f.val
  have hx : projector P Q horth s x = x := correctableBallRay_in_sector P Q horth ψ hψ e.val
  have hy : projector P Q horth t y = y := correctableBallRay_in_sector P Q horth ψ hψ f.val
  have hz : projector P Q horth s y = 0 := by
    rw [← hy, ← Module.End.mul_apply, projector_mul_of_ne P Q horth s t hst, LinearMap.zero_apply]
  change inner ℂ x y = 0
  rw [← hx, ← LinearMap.adjoint_inner_right, projector_adjoint, hz, inner_zero_right]

def correctableBallProjector (ψ : Reg) (r : ℕ) : Operator Reg :=
  finiteRayProjector (fun e : SmallPauliClasses P Q r => correctableBallRay P Q ψ e.val)

theorem correctableBallProjector_isStarProjection {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1) :
    IsStarProjection (correctableBallProjector P Q ψ r) :=
  finiteRayProjector_isStarProjection _ (correctableBallRays_orthonormal P Q horth hd hr ψ hψ hn)

theorem correctableBallProjector_on_ray {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1)
    (e : Ω) (he : cssCosetWeight SX SZ e ≤ r) :
    correctableBallProjector P Q ψ r (correctableBallRay P Q ψ e) = correctableBallRay P Q ψ e :=
  finiteRayProjector_on_ray _ (correctableBallRays_orthonormal P Q horth hd hr ψ hψ hn) ⟨e, he⟩

theorem correctableBallProjector_born_nonneg (ψ u : Reg) (r : ℕ) :
    0 ≤ (inner ℂ u (correctableBallProjector P Q ψ r u)).re :=
  finiteRayProjector_born_nonneg _ _

variable (hP : Function.Surjective P) (hQ : Function.Surjective Q)

private theorem nativeGibbs_on_fixed_sector (gap : κZ ⊕ κX → ℝ) (β : ℝ) (s : Syn) (v : Reg)
    (hv : projector P Q horth s v = v) :
    (nativeGibbs P Q horth hP hQ gap β).toOperator v =
      (((multiplicity P Q : ℝ)⁻¹ * gibbsWordProbability gap β s : ℝ) : ℂ) • v := by
  let b := syndromeBasis P Q horth hP hQ
  have hz (j : SyndromeIndex P Q) (hj : j.1 ≠ s) : inner ℂ (b j) v = 0 := by
    have hj' : projector P Q horth j.1 (b j) = b j :=
      (projector_fixed_iff P Q horth j.1 _).mpr (check_on_syndromeBasis P Q horth hP hQ j)
    have hzero : projector P Q horth s (b j) = 0 := by
      rw [← hj', ← Module.End.mul_apply, projector_mul_of_ne P Q horth s j.1 hj.symm, LinearMap.zero_apply]
    calc
      _ = inner ℂ (b j) (projector P Q horth s v) := congrArg (inner ℂ (b j)) hv.symm
      _ = inner ℂ (projector P Q horth s (b j)) v := by rw [← LinearMap.adjoint_inner_right, projector_adjoint]
      _ = _ := by rw [hzero, inner_zero_left]
  conv_lhs => rw [← b.sum_repr' v]
  conv_rhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.1 = s
  · change inner ℂ (b j) v • (nativeGibbs P Q horth hP hQ gap β).toOperator (b j) = _
    rw [show (nativeGibbs P Q horth hP hQ gap β).toOperator (b j) =
      (((multiplicity P Q : ℝ)⁻¹ * gibbsWordProbability gap β j.1 : ℝ) : ℂ) • b j from
        nativeGibbs_independent_on_basis P Q horth hP hQ gap β j, hj, smul_comm]
  · simp only [hz j hj, zero_smul, smul_zero]

/-- The physical Gibbs mass in the correctable-ball rays is at most
one over the common syndrome-space dimension. -/
theorem correctableBallProjector_gibbs_le {d r : ℕ}
    (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks P Q horth) d) (hr : 2 * r < d)
    (ψ : Reg) (hψ : projector P Q horth 0 ψ = ψ) (hn : inner ℂ ψ ψ = 1) (gap : κZ ⊕ κX → ℝ) (β : ℝ) :
    (LinearMap.trace ℂ Reg (correctableBallProjector P Q ψ r * (nativeGibbs P Q horth hP hQ gap β).toOperator)).re ≤
      (multiplicity P Q : ℝ)⁻¹ := by
  classical
  let v (e : SmallPauliClasses P Q r) := correctableBallRay P Q ψ e.val
  let s (e : SmallPauliClasses P Q r) := cssCosetSyndrome P Q horth e.val
  let p := gibbsWordProbability gap β
  let m := (multiplicity P Q : ℝ)⁻¹
  have he (e : SmallPauliClasses P Q r) :
      inner ℂ (v e) ((nativeGibbs P Q horth hP hQ gap β).toOperator (v e)) = (m * p (s e) : ℝ) := by
    rw [nativeGibbs_on_fixed_sector P Q horth hP hQ gap β (s e) _ (correctableBallRay_in_sector P Q horth ψ hψ e.val),
      inner_smul_right]
    change _ * inner ℂ (correctableBallRay P Q ψ e.val) (correctableBallRay P Q ψ e.val) = _
    rw [correctableBallRay_normalized P Q ψ hn, mul_one]
  have hinj : Function.Injective s := fun a b h =>
    Subtype.ext (cssCosetSyndrome_injOn_smallWeight P Q horth hd hr a.property b.property h)
  have hsum : (∑ x : Syn, p x) = 1 := by
    unfold p gibbsWordProbability
    rw [← Fintype.prod_sum]
    simp [sum_syndromeBitProbability]
  have hp : ∑ e, p (s e) ≤ 1 := by
    have hset : (Finset.univ.image s) ⊆ (Finset.univ : Finset Syn) := Finset.subset_univ _
    rw [← Finset.sum_image (fun _ _ _ _ h => hinj h), ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hset (fun x _ _ => Finset.prod_nonneg fun a _ =>
      syndromeBitProbability_nonneg (β * gap a) (x a))
  change (LinearMap.trace ℂ Reg (finiteRayProjector v * (nativeGibbs P Q horth hP hQ gap β).toOperator)).re ≤ m
  rw [trace_finiteRayProjector, Complex.re_sum]
  simp only [he, Complex.ofReal_re, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (by unfold m; positivity) hp

end

end QLDPCEncoding
