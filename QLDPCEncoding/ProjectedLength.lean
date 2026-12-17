import QLDPCEncoding.ProjectedTerms

namespace QLDPCEncoding.AddressBlocks
open OrderedTranslationTerms

/-- Projecting the translations cannot increase their number, even for
an input list containing duplicates and cancellations. -/
theorem down_length {I G H : Type} [DecidableEq I] [DecidableEq H] {r : ℕ}
    (rows : Fin r ≃ I) (p : G → H) (ts : List (TranslationTerm I I G)) :
    (down rows p ts).length ≤ ts.length := by
  let tag := fun t : TranslationTerm I I G => (t.destination,t.source,p t.shift)
  let gen := fun t : TranslationTerm I I G => p t.shift
  let ks := keys (enumerate rows) (enumerate rows) ts gen weight
  have h : ks.toFinset ⊆ (ts.map tag).toFinset := by
    rintro ⟨j,i,g⟩ h
    have hn := (mem_keys_iff _ _ ts gen weight (mem_enumerate rows) (mem_enumerate rows)
      j i g).mp (List.mem_toFinset.mp h)
    by_contra hx
    apply hn
    have he : (ts.map fun t => if gen t = g then weight j i t else 0) =
        ts.map (fun _ => 0) := by
      apply List.map_congr_left
      intro t ht
      simp only [weight]
      split
      · rename_i hg
        apply if_neg
        rintro ⟨hj,hi⟩
        apply hx
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,Prod.ext hj.symm (Prod.ext hi.symm hg)⟩)
      · rfl
    simp [coefficient,he]
  have hu : ks.Nodup := keys_nodup _ _ _ _ _ (enumerate_nodup rows) (enumerate_nodup rows)
  have ht := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup hu,List.length_map] at ht
  rw [down,terms,List.length_map]
  exact ht

end QLDPCEncoding.AddressBlocks
