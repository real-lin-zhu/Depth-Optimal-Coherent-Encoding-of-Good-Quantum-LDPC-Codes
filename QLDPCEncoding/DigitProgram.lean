import QLDPCEncoding.AddressRecipe
import QLDPCEncoding.GroupEnumeration

namespace QLDPCEncoding.AddressLevel.Recipe
open FreeSeed FreeSeed.Arithmetic ExpandingTowerLevel TailEvaluation

/-- The seed stores a binary index. Extensions combine the coefficient
word with the recursively issued quotient index. -/
def digitProgram (t : ℕ) {I : Type} (R : Recipe I) :
    Option (Σ Z : Built I, GroupEnumeration Z.level R.height) :=
  match hz : R.build t with
  | none => none
  | some Z => some ⟨Z,(R.build_depth hz) ▸ Z.enumeration⟩

theorem digitProgram_build {I : Type} (R : Recipe I) (t : ℕ) :
    (R.digitProgram t).map Sigma.fst = R.build t := by
  unfold digitProgram
  split <;> symm <;> assumption

end QLDPCEncoding.AddressLevel.Recipe
