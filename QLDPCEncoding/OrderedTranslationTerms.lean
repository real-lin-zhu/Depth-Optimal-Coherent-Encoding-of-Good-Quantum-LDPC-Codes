import QLDPCEncoding.TranslationTerms
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Ordered lists of binary translation coefficients

Scan the supplied row and column orders and the distinct addresses from
the generator list. Each coefficient is the sum of all contributions to
that address, so equal translations cancel in pairs. The scan only visits
addresses named by the local data.
-/

namespace QLDPCEncoding.OrderedTranslationTerms

variable {A I J X : Type*} [DecidableEq X]

def coefficient (labels : List A) (generator : A → X) (weight : J → I → A → Bit)
    (j : J) (i : I) (g : X) : Bit :=
  (labels.map fun a => if generator a = g then weight j i a else 0).sum

def keys (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Bit) : List (J × I × X) :=
  (rows ×ˢ (columns ×ˢ (labels.map generator).dedup)).filter
    fun p => decide (coefficient labels generator weight p.1 p.2.1 p.2.2 ≠ 0)

def terms (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Bit) : List (TranslationTerm I J X) :=
  (keys rows columns labels generator weight).map fun p => ⟨p.2.1, p.1, p.2.2⟩

theorem length_terms_le (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Bit) :
    (terms rows columns labels generator weight).length ≤ rows.length * columns.length * labels.length := by
  have hcard : (labels.map generator).dedup.length ≤ labels.length := by
    simpa only [List.length_map] using (List.dedup_sublist (labels.map generator)).length_le
  rw [terms, List.length_map]
  calc
    _ ≤ (rows ×ˢ (columns ×ˢ (labels.map generator).dedup)).length := List.length_filter_le _ _
    _ ≤ _ := by
      rw [List.length_product, List.length_product, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)

theorem keys_nodup (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Bit) (hr : rows.Nodup) (hc : columns.Nodup) :
    (keys rows columns labels generator weight).Nodup :=
  (hr.product (hc.product (List.nodup_dedup _))).filter _

theorem mem_keys_iff (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Bit) (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ columns)
    (j : J) (i : I) (g : X) :
    (j, i, g) ∈ keys rows columns labels generator weight ↔ coefficient labels generator weight j i g ≠ 0 := by
  simp only [keys, List.mem_filter, List.mem_product, hr j, hc i, List.mem_dedup, true_and,
    decide_eq_true_eq]
  refine ⟨And.right, fun hn => ⟨?_, hn⟩⟩
  by_contra hmissing
  apply hn
  have he : (labels.map fun a => if generator a = g then weight j i a else 0) = labels.map (fun _ => 0) := by
    apply List.map_congr_left
    intro a ha
    exact if_neg (fun h => hmissing (List.mem_map.mpr ⟨a, ha, h⟩))
  simp [coefficient, he]

def decodeTerm {G : Type*} (decode : X → G) (t : TranslationTerm I J X) :
    TranslationTerm I J G :=
  ⟨t.source, t.destination, decode t.shift⟩

section Compare

variable {G : Type*} [Group G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem decoded_terms_perm (rows : List J) (columns : List I) (labels : List A) (generator : A → X)
    (weight : J → I → A → Bit) (hr : rows.Nodup) (hc : columns.Nodup)
    (ha : ∀ j, j ∈ rows) (hb : ∀ i, i ∈ columns)
    (decode : X ≃ G) (M : Matrix J I (MonoidAlgebra Bit G))
    (hcoeff : ∀ j i g, coefficient labels generator weight j i g = (M j i).coeff (decode g)) :
    ((terms rows columns labels generator weight).map (decodeTerm decode)).Perm (translationTerms M) := by
  let E : J × I × X ≃ J × I × G :=
    (Equiv.refl J).prodCongr ((Equiv.refl I).prodCongr decode)
  let ks := keys rows columns labels generator weight
  have hks : (ks.map E).Nodup := (keys_nodup rows columns labels generator weight hr hc).map E.injective
  have hperm : (ks.map E).Perm (translationSupport M).toList := by
    rw [List.perm_ext_iff_of_nodup hks (translationSupport M).nodup_toList]
    rintro ⟨j, i, x⟩
    have hm : (j, i, x) ∈ ks.map E ↔ (j, i, decode.symm x) ∈ ks := by
      constructor
      · intro h
        obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        have h' := congrArg E.symm he
        rw [Equiv.symm_apply_apply] at h'
        change p = (j, i, decode.symm x) at h'
        rwa [h'] at hp
      · intro h
        exact List.mem_map.mpr ⟨(j, i, decode.symm x), h, by simp [E]⟩
    rw [hm, Finset.mem_toList, mem_translationSupport, mem_keys_iff rows columns labels generator weight ha hb,
      hcoeff, Equiv.apply_symm_apply]
  let build (p : J × I × G) : TranslationTerm I J G := ⟨p.2.1, p.1, p.2.2⟩
  have hl : (terms rows columns labels generator weight).map (decodeTerm decode) = (ks.map E).map build := by
    simp [terms, ks, build, E, decodeTerm, List.map_map, Function.comp_def]
  have hm : (translationSupport M).toList.map build = translationTerms M := rfl
  rw [hl, ← hm]
  exact hperm.map build

end Compare

end QLDPCEncoding.OrderedTranslationTerms
