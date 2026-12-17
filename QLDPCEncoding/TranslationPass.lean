import QLDPCEncoding.TranslationWords

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT InverseListing BinaryAddress TailEvaluation

inductive TranslationPass (w n : ℕ) : NumericRows → ℕ → Prop
  | scan {I G : Type} [Group G] (ar : Arithmetic G)
      (o : Fin n ≃ I × G) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
      (f : I × G → Counted (List Bool))
      (hf : ∀ p, (f p).value = digits (w+1) (o.symm p).val)
      (he : (translationWords ar go ts w f n).value =
        words (w+1) (translations o go ts).layers) :
      TranslationPass w n (translations o go ts) (translationWords ar go ts w f n).work

def TranslationBudget (w n : ℕ) (a : NumericRows) (extra : ℕ) :=
  ∃ c, TranslationPass w n a c ∧ c ≤ extra * recordPrice w

theorem TranslationBudget.increase {w n e e' : ℕ} {a : NumericRows}
    (h : TranslationBudget w n a e) (he : e ≤ e') : TranslationBudget w n a e' := by
  obtain ⟨c,hc,hw⟩ := h
  exact ⟨c,hc,hw.trans (Nat.mul_le_mul_right _ he)⟩

theorem translationBudget {I G : Type} [Group G] {n : ℕ} (ar : Arithmetic G)
    (o : Fin n ≃ (I × G)) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (w : ℕ) (f : I × G → Counted (List Bool)) (price : ℕ)
    (hf : ∀ p, (f p).value = digits (w+1) (o.symm p).val ∧
      (f p).work ≤ price+25*(1+(w+1))^2) :
    TranslationBudget w n (translations o go ts)
      ((scanTranslations ar o go ts).work+ts.length*(go.items.length*(2*price))) := by
  obtain ⟨he,hb⟩ := translationWords_spec ar o go ts w f price hf
  rw [(scanTranslations_spec ar o go ts).1] at he
  exact ⟨_,.scan ar o go ts f (fun p => (hf p).1) he,hb⟩

theorem productBudget {I G : Type} [Group G] {r q : ℕ} (ar : Arithmetic G)
    (rows : Fin r ≃ I) (go : Fin q ≃ G) (ts : List (TranslationTerm I I G))
    (w : ℕ) (hw : r*q ≤ 2^(w+1)) :
    let o := finProdFinEquiv.symm.trans (rows.prodCongr go)
    let a := scanTranslations ar o (numericOrder go) ts
    TranslationBudget w (r*q) a.value a.work := by
  intro o a
  let f := fun p : I × G => BinaryAddress.combine (w+1) (digits (w+1) q)
    (digits (w+1) (rows.symm p.1).val) (digits (w+1) (go.symm p.2).val)
  unfold a
  rw [(scanTranslations_spec _ _ _ _).1]
  have hf : ∀ p, (f p).value = digits (w+1) (o.symm p).val ∧
      (f p).work ≤ 0+25*(1+(w+1))^2 := by
    intro p
    obtain ⟨he,hc⟩ := combine_spec (rows.symm p.1) (go.symm p.2) (w+1) hw
    exact ⟨he,hc.trans (by nlinarith)⟩
  simpa only [mul_zero,add_zero] using translationBudget ar o (numericOrder go) ts w f 0 hf

end QLDPCEncoding.FastLine.NumericRows
