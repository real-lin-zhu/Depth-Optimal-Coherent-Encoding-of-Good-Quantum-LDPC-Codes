import QLDPCEncoding.FreeSeed
import QLDPCEncoding.WalkEnergy

namespace QLDPCEncoding.ExpandingTowerLevel
open FreeSeed
noncomputable section

/-- The same element of Γ provides a label in every truncation. -/
def project (s : ℕ) : Γ →* seed s :=
  ((Units.map (proj s).toMonoidHom).comp Γ.subtype).codRestrict (seed s)
    (fun x => ⟨x.val,x.property,rfl⟩)

variable {I : Type} (u : I → Γ)

/-- Displacement input from property (T) in Appendix B.1. -/
def Displacement (κ : ℝ) : Prop :=
  ∀ (t : ℕ) (f : seed (t+2) → ℝ), (∑ x, f x) = 0 →
    ∃ i, κ ^ 2 * sumSquares f ≤ squareDisplacement (Equiv.mulRight (project (t+2) (u i))) f

end
end QLDPCEncoding.ExpandingTowerLevel
