import QLDPCEncoding.FreeSeed
import QLDPCEncoding.TailProjection

namespace QLDPCEncoding
open DegreeCorrection
noncomputable section

def SeedPeriods (G : Type) [Group G] (bound : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ j : ℕ, 2 ^ j ≤ bound ∧
    ∀ M : Matrix I I (MonoidAlgebra Bit G), reduce I G M = 1 → M ^ (2 ^ j : ℕ) = 1

theorem freePeriods (s : ℕ) :
    SeedPeriods (FreeSeed.seed s) (2 * ((s-1) * Nat.log 2 (Fintype.card (FreeSeed.seed s)) + 1)) := by
  obtain ⟨j,hj,hp⟩ := FreeSeed.period s
  exact fun I _ _ => ⟨j,hj,hp I⟩

variable {bound : ℕ}
variable {G H : Type} [Group G] [Group H]

theorem SeedPeriods.transfer (e : G ≃* H) (h : SeedPeriods H bound) : SeedPeriods G bound := by
  intro I _ _
  obtain ⟨j,hb,hp⟩ := h I
  refine ⟨j,hb,fun M hm => ?_⟩
  let f := MonoidAlgebra.domCongr Bit Bit e
  let F : Matrix I I (MonoidAlgebra Bit G) →+* Matrix I I (MonoidAlgebra Bit H) :=
    f.toAlgHom.toRingHom.mapMatrix
  have ha (x : MonoidAlgebra Bit G) : augmentation (f x) = augmentation x := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      have he : f (MonoidAlgebra.of Bit G g) = MonoidAlgebra.of Bit H (e g) :=
        MonoidAlgebra.domCongr_single e g 1
      rw [he,augmentation_of,augmentation_of]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | smul r x hx => rw [map_smul,map_smul,hx,map_smul]
  have hu : reduce I H (F M) = 1 := by
    rw [← hm]
    ext i j
    exact ha _
  have ht := hp _ hu
  rw [← map_pow,← map_one F] at ht
  apply Matrix.ext
  intro i j
  exact f.injective (congrFun (congrFun ht i) j)

variable [Fintype G] (E : Subgroup G) [E.Normal]
local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _

/-- Push the period through the exact reduction used in FastLine.realizedKernel. -/
theorem reducedPeriod (h : SeedPeriods (G ⧸ E) bound) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ j : ℕ, 2 ^ j ≤ bound ∧
      ∀ M : Matrix I I (MonoidAlgebra Bit G), reduce I G M = 1 →
        reduce (I × (G ⧸ E)) E (expandedRegular E M) ^ (2 ^ j : ℕ) = 1 := by
  obtain ⟨j,hb,hp⟩ := h I
  refine ⟨j,hb,fun M hm => ?_⟩
  have hu : reduce I (G ⧸ E) ((quotientAlgebra E).toRingHom.mapMatrix M) = 1 := by
    rw [← hm]
    ext i j
    exact quotientAlgebra_augmentation E _
  change (expandedRegular E M).map (augmentation (E := E)) ^ (2 ^ j : ℕ) = 1
  rw [reduced_expandedRegular,← map_pow,← map_pow,hp _ hu,map_one,map_one]

/-- First extension in Theorem 3, with the actual truncation parameter
and the quotient isomorphism of Lemma 1. -/
theorem freeReducedPeriod (s : ℕ) (e : (G ⧸ E) ≃* FreeSeed.seed s)
    (I : Type) [Fintype I] [DecidableEq I] :
    ∃ j : ℕ, 2 ^ j ≤ 2 * ((s-1) * Nat.log 2 (Fintype.card (FreeSeed.seed s)) + 1) ∧
      ∀ M : Matrix I I (MonoidAlgebra Bit G), reduce I G M = 1 →
        reduce (I × (G ⧸ E)) E (expandedRegular E M) ^ (2 ^ j : ℕ) = 1 :=
  reducedPeriod E (SeedPeriods.transfer e (freePeriods s)) I

end
end QLDPCEncoding
