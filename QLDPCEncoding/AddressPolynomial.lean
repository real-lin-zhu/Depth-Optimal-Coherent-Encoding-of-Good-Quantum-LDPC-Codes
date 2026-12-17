import QLDPCEncoding.TowerMeter
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace QLDPCEncoding.AddressLevel.Recipe
open Polynomial FreeSeed.Arithmetic BinaryKernelElimination

private def PolynomialCost (f : ℕ → ℕ) := ∃ p : Polynomial ℕ, ∀ n, f n = p.eval n

private theorem fixed (c : ℕ) : PolynomialCost (fun _ => c) :=
  ⟨C c,fun _ => (eval_C).symm⟩

private theorem input : PolynomialCost (fun n => n) :=
  ⟨Polynomial.X,fun _ => by simp⟩

private theorem plus {f g : ℕ → ℕ} (a : PolynomialCost f) (b : PolynomialCost g) :
    PolynomialCost (fun n => f n + g n) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨p+q,fun n => by simp only [eval_add,h,k]⟩

private theorem times {f g : ℕ → ℕ} (a : PolynomialCost f) (b : PolynomialCost g) :
    PolynomialCost (fun n => f n * g n) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨p*q,fun n => by simp only [eval_mul,h,k]⟩

set_option maxHeartbeats 1000000 in
/-- The coefficients and degree are fixed before the level is chosen. -/
theorem polynomial {I : Type} (R : Recipe I) :
    ∃ p : Polynomial ℕ, ∀ n, R.limit n = p.eval n := by
  change PolynomialCost (fun n => R.limit n)
  induction R with
  | base order g one =>
    simp only [limit,seedBound,roundBudget,scanBudget,seedCalls,inverseCost,productCost]
    repeat' first | exact input | exact fixed _ | apply plus | apply times
  | next R k j m u w P ih =>
    simp only [limit,nextBound,Meter.prepCost,Meter.compareCost,Meter.scannedBound,Meter.rowCost,
      Meter.cellBudget,BinaryAddress.readBudget,GroupEnumeration.keyBudget,digitBudget,scanCost,
      Meter.catalogCost,scanRowBudget,accessBudget,pow_two]
    repeat' first | exact ih | exact input | exact fixed _ | apply plus | apply times

theorem boundedPolynomial {I : Type} (R : Recipe I) :
    ∃ p : Polynomial ℕ, ∀ t B, R.Bounded t B →
      ∃ Z, R.build t = some Z ∧ Z.level = B ∧ Z.setup + Z.meter.bound ≤ p.eval Z.scale := by
  obtain ⟨p,hp⟩ := R.polynomial
  refine ⟨p,fun t B h => ?_⟩
  obtain ⟨Z,hZ,he,_,hw⟩ := h
  exact ⟨Z,hZ,he,(hw _ le_rfl).trans_eq (hp _)⟩

end QLDPCEncoding.AddressLevel.Recipe
