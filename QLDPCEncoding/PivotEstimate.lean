import QLDPCEncoding.PivotPattern
import QLDPCEncoding.ExtensionEstimate

namespace QLDPCEncoding.FastLine
open OrderedTranslationTerms AddressBlocks
variable {I X G A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Group X] [Fintype X] [DecidableEq X] [Group G] [Fintype G] [DecidableEq G]
    {L : PairedLabels A G} {H : Matrix I A Bit}

def PivotEstimate (r Δ k g : ℕ) (a : Cost) : Prop :=
  ∃ m f : ℕ, 2^256 ≤ m ∧ m ≤ Nat.log 2 g ∧ f < m ∧
    (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 ∧
    a.work ≤ (1+workFactor 80 k)*(r*g) ∧
    a.gates ≤ lineConstant r Δ k*g*(1+f) ∧ a.depth ≤ lineConstant r Δ k*(1+m)

theorem estimatePivot (e : X ≃* G) (P : SystematicNativePivot L H)
    (cost : Terms I X → Cost) (ts : Terms I X) (k : ℕ)
    (hc : LineEstimate (Fintype.card I*Fintype.card I*Fintype.card A) k cost)
    (ht : (ts.map (decodeTerm e)).Perm
      (translationTerms (inverseAugmentationUnit P.pivot*P.pivot).val)) :
    let u := sparseCost (descend e.symm.toMonoidHom (inverseAugmentationUnit P.pivot)).val
    PivotEstimate (Fintype.card I) (Fintype.card A) k (Fintype.card G)
      (u.thenDo (cost ts) (Fintype.card (I × X))) := by
  obtain ⟨m,f,hm,hl,hf,hs,hb⟩ := hc
  have hn := ht.length_eq.le.trans (pivotTerms P)
  rw [List.length_map] at hn
  obtain ⟨hw,hg,hd⟩ := hb ts hn
  have ha := (AddressBlocks.perm e (inverseAugmentationUnit P.pivot)).length_eq.le.trans
    (binaryTerms P.pivot)
  rw [List.length_map] at ha
  have he := Fintype.card_congr e.toEquiv
  rw [← he,Fintype.card_prod]
  exact ⟨m,f,hm,hl,hf,hs,normalizationBudget _ ha hw.bound hg hd⟩

end QLDPCEncoding.FastLine
