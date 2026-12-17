import QLDPCEncoding.NativeEndpointRank
import QLDPCEncoding.RightTranslationLayers
import QLDPCEncoding.BinaryLift
import QLDPCEncoding.TranslationTerms

/-!
# Native translation descriptors and their costs

Local changes of label basis on either side of a shifted endpoint keep
all translations in the original generator list. This bounds the round
and load descriptors before any address expansion.
-/

namespace QLDPCEncoding

open scoped Matrix

noncomputable section

variable {A G I J : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The shifted endpoint after reading the columns of a local change of basis. -/
def normalizedShiftedBlock (L : PairedLabels A G) (H : Matrix J A Bit) (C : Matrix A I Bit) :
    Matrix J I (MonoidAlgebra Bit G) :=
  (leftGroupStack L H).submatrix (fun j => (true, j)) id *
    C.map (algebraMap Bit (MonoidAlgebra Bit G))

theorem normalizedShiftedBlock_terms_le (L : PairedLabels A G) (H : Matrix J A Bit)
    (C : Matrix A I Bit) (N : Matrix J J Bit) :
    (translationTerms (N.map (algebraMap Bit (MonoidAlgebra Bit G)) *
      normalizedShiftedBlock L H C : Matrix J I (MonoidAlgebra Bit G))).length ≤
      Fintype.card J * Fintype.card I * Fintype.card A := by
  let s := (Finset.univ : Finset A).image L.generator
  have hs : s.card ≤ Fintype.card A := by
    simpa only [Finset.card_univ] using
      (Finset.card_image_le (s := (Finset.univ : Finset A)) (f := L.generator))
  refine (length_translationTerms_le _ s ?_).trans (Nat.mul_le_mul_left _ hs)
  intro j i g hg
  unfold normalizedShiftedBlock
  rw [← Matrix.mul_assoc]
  apply coeff_zero_after_local_changes
  intro c a
  have h : L.generator a ≠ g := fun he => hg (he ▸ Finset.mem_image_of_mem L.generator (Finset.mem_univ a))
  change (MonoidAlgebra.single (L.generator a) (H c (L.inverse a))).coeff g = 0
  simp [Finsupp.single_apply, h]

end

end QLDPCEncoding
