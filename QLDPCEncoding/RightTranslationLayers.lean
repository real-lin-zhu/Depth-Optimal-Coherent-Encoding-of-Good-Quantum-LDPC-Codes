import QLDPCEncoding.OppositeRegular
import QLDPCEncoding.TranslationLayers

/-!
# Right translation matchings

Inverting the source and target addresses relabels a left translation
matching without changing its depth or the number of its gates.
-/

namespace QLDPCEncoding

noncomputable section

namespace Matching

variable {I J I' J' : Type*}

def relabel (m : Matching I J) (source : I ≃ I') (target : J ≃ J') : Matching I' J' where
  edges := m.edges.map (target.prodCongr source).toEmbedding
  targets := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (target.prodCongr source) (m.targets ha' hb' (target.injective h))
  controls := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (target.prodCongr source) (m.controls ha' hb' (source.injective h))

theorem relabel_linear_apply [DecidableEq J] [DecidableEq J']
    (m : Matching I J) (source : I ≃ I') (target : J ≃ J') (x : Bits I') (j : J') :
    (m.relabel source target).linear x j = m.linear (x ∘ source) (target.symm j) := by
  rw [linear_apply, linear_apply, relabel, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  change (if target e.1 = j then x (source e.2) else 0) =
    (if e.1 = target.symm j then x (source e.2) else 0)
  simp only [← target.eq_symm_apply]

end Matching

variable {I J G : Type*} [Group G] [Fintype G]

def TranslationTerm.rightMatching (t : TranslationTerm I J G) : Matching (I × G) (J × G) :=
  t.matching.relabel ((Equiv.refl I).prodCongr (Equiv.inv G))
    ((Equiv.refl J).prodCongr (Equiv.inv G))

@[simp] theorem TranslationTerm.rightMatching_card (t : TranslationTerm I J G) :
    t.rightMatching.edges.card = Fintype.card G := by
  simp [TranslationTerm.rightMatching, Matching.relabel]

def rightTranslationLayers (terms : List (TranslationTerm I J G)) : SparseLayers (I × G) (J × G) :=
  terms.map TranslationTerm.rightMatching

theorem rightTranslationLayers_length (terms : List (TranslationTerm I J G)) :
    (rightTranslationLayers terms).length = terms.length := by simp [rightTranslationLayers]

theorem rightTranslationLayers_gateCount (terms : List (TranslationTerm I J G)) :
    (rightTranslationLayers terms).gateCount = (translationLayers terms).gateCount := by
  simp [rightTranslationLayers, translationLayers, SparseLayers.gateCount, Function.comp_def]

variable [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq G]

theorem rightTranslationLayers_regularLine (terms : List (TranslationTerm I J G)) :
    (rightTranslationLayers terms).linear = rightRegularLine (terms.map TranslationTerm.matrix).sum := by
  apply LinearMap.ext
  intro x
  funext ⟨j, g⟩
  change (rightTranslationLayers terms).linear x (j, g) =
    regularLine (terms.map TranslationTerm.matrix).sum (reverseAddress x) (j, g⁻¹)
  rw [← translationLayers_regularLine]
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    change t.rightMatching.linear x (j, g) + (rightTranslationLayers ts).linear x (j, g) =
      t.matching.linear (reverseAddress x) (j, g⁻¹) +
        (translationLayers ts).linear (reverseAddress x) (j, g⁻¹)
    rw [ih, TranslationTerm.rightMatching, Matching.relabel_linear_apply]
    rfl

end

end QLDPCEncoding
