import QLDPCEncoding.NativeCheckSpaces

/-!
# Qubit degrees of the labelled checks

At a fixed face and vertex type, the address of a check containing the
face is determined. Only the two local tensor indices remain to be counted.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic

noncomputable section

private theorem degree_le {U V G : Type} [Fintype U] [Fintype V] [Fintype G]
    (value : Bool × Face U V G → Bit) (address : Bool → G)
    (h : ∀ i u v g, value (i, u, v, g) ≠ 0 → g = address i) :
    HammingWeight value ≤ 2 * Fintype.card U * Fintype.card V := by
  classical
  let label (t : Bool × U × V) : Bool × Face U V G := (t.1, t.2.1, t.2.2, address t.1)
  calc
    HammingWeight value ≤ (Finset.univ.image label).card := by
      apply Finset.card_le_card
      rintro ⟨i, u, v, g⟩ hg
      have hne : value (i, u, v, g) ≠ 0 := (Finset.mem_filter.mp hg).2
      exact Finset.mem_image.mpr ⟨(i, u, v), Finset.mem_univ _, by rw [h i u v g hne]⟩
    _ ≤ (Finset.univ : Finset (Bool × U × V)).card := Finset.card_image_le
    _ = _ := by simp [mul_assoc]

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq G]
variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)

theorem nativeXChecks_degree_le (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (p : Face A B G) :
    HammingWeight (fun i => parityCheckRow (nativeXChecks L R H J KB) i p) ≤
      2 * Fintype.card C * Fintype.card F := by
  apply degree_le _ (fun i => (L.corner R i i p).2.2)
  intro i c f g h
  rw [nativeXChecks_row] at h
  by_contra hn
  exact h (if_neg (Ne.symm hn))

theorem nativeZChecks_degree_le (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (p : Face A B G) :
    HammingWeight (fun i => parityCheckRow (nativeZChecks L R H J KA) i p) ≤
      2 * Fintype.card E * Fintype.card D := by
  apply degree_le _ (fun i => (L.corner R (!i) i p).2.2)
  intro i e d g h
  rw [nativeZChecks_row] at h
  by_contra hn
  exact h (if_neg (Ne.symm hn))

end

end QLDPCEncoding
