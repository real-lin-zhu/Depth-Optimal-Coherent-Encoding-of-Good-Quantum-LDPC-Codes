import QLDPCEncoding.OrderedLoads
import QLDPCEncoding.OccupiedLines

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

def exchange (A G : Type) : A × (A × G) ≃ Face A A G :=
  ⟨fun p => (p.2.1,p.1,p.2.2),fun p => (p.2.1,p.1,p.2.2),fun _ => rfl,fun _ => rfl⟩

def shear (right : Bool) :=
  let e := (Equiv.refl A).prodCongr (D.wires s G)
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  placeLines labels (cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go)))
    (cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go)))
    (if right then e else e.trans (exchange A G)) (D.loadRows s rows labels go gen right)
    (if right then relabelRows f c else c)

variable (L : PairedLabels A G) (hf : L.inverse = flip) (hG : IsPGroup 2 G)
    (hg : ∀ i, gen i = L.generator i)

include hg in
theorem leftSpec (u : Cost)
    (hc : Issued c (regularLine ((D.atGroup L hf hG).pivot⁻¹).val) u)
    (fit : 2*Fintype.card (I × G) + u.work ≤ (Fintype.card A-1)*Fintype.card (A × G)) :
    let P := D.atGroup L hf hG
    let V := translationLayers (translationTerms P.loadBlock)
    ∃ l, D.shear s rows labels go gen c false = some l ∧ CNOT.ValidLayers l ∧
      CNOT.linearRun l.flatten = leftLine (regularLine P.shearUnit.val) ∧
      l.flatten.length ≤ Fintype.card A * (4*u.gates + 2*V.gateCount + 2*Fintype.card (I × G)) ∧
      l.length ≤ Fintype.card A * (4*u.depth + 2*V.length + 2) := by
  intro P V
  let ts : List (TranslationTerm (↥P.inputLabels) I G) := D.loads s rows labels gen
  let W := translationLayers ts
  have hp : ts.Perm (translationTerms P.loadBlock) := D.loads_perm L hf hG s rows labels gen hg
  have he : W.gateCount = V.gateCount ∧ W.length = V.length := by
    unfold W V
    simp only [translationLayers_gateCount,
      translationLayers_length,hp.length_eq,and_self]
  have hv : Orders (D.loadRows s rows labels go gen false) W :=
    D.loadRows_spec s rows labels go gen false
  have ha : W.linear = regularLine P.loadBlock := by
    unfold W
    rw [translationLayers_regularLine,(hp.map TranslationTerm.matrix).sum_eq,sum_translationTerms_matrix]
  have hi := hc
  rw [← he.1,← he.2]
  unfold shear
  simp only [Bool.false_eq_true,if_false,if_true]
  apply placeLines_spec _ _ _ _ _ _ W hv (regularLineUnit P.pivot) u hi
  · rw [← Fintype.card_sum,Fintype.card_congr P.splitWires]
    exact fit
  · intro x i v
    rw [ha,D.wires_eq L hf hG s]
    exact congrFun (P.leftShear_split (fun q => x (q.1,i,q.2))) v


include hg in
theorem rightSpec (u : Cost)
    (hc : Issued c (regularLine ((D.atGroup L hf hG).pivot⁻¹).val) u)
    (fit : 2*Fintype.card (I × G) + u.work ≤ (Fintype.card A-1)*Fintype.card (A × G)) :
    let P := D.atGroup L hf hG
    let V := rightTranslationLayers (translationTerms P.loadBlock)
    ∃ l, D.shear s rows labels go gen c true = some l ∧ CNOT.ValidLayers l ∧
      CNOT.linearRun l.flatten = rightLine (rightRegularLine P.shearUnit.val) ∧
      l.flatten.length ≤ Fintype.card A * (4*u.gates + 2*V.gateCount + 2*Fintype.card (I × G)) ∧
      l.length ≤ Fintype.card A * (4*u.depth + 2*V.length + 2) := by
  intro P V
  let ts : List (TranslationTerm (↥P.inputLabels) I G) := D.loads s rows labels gen
  let W := rightTranslationLayers ts
  have hp : ts.Perm (translationTerms P.loadBlock) := D.loads_perm L hf hG s rows labels gen hg
  have he : W.gateCount = V.gateCount ∧ W.length = V.length := by
    unfold W V
    simp only [rightTranslationLayers_gateCount,rightTranslationLayers_length,translationLayers_gateCount,
      translationLayers_length,hp.length_eq,and_self]
  have hv : Orders (D.loadRows s rows labels go gen true) W :=
    D.loadRows_spec s rows labels go gen true
  have ha : W.linear = rightRegularLine P.loadBlock := by
    unfold W
    rw [rightTranslationLayers_regularLine,(hp.map TranslationTerm.matrix).sum_eq,sum_translationTerms_matrix]
  have hi : Issued (relabelRows ((Equiv.refl I).prodCongr (Equiv.inv G)) c)
      (rightRegularLine (P.pivot⁻¹).val) u := by
    apply hc.renumber
    rintro x ⟨i,g⟩
    change regularLine (P.pivot⁻¹).val (reverseAddress x) (i,(g⁻¹)⁻¹) = _
    rw [inv_inv]
    rfl
  rw [← he.1,← he.2]
  unfold shear
  simp only [Bool.false_eq_true,if_false,if_true]
  apply placeLines_spec _ _ _ _ _ _ W hv (rightRegularLineUnit P.pivot) u hi
  · rw [← Fintype.card_sum,Fintype.card_congr P.splitWires]
    exact fit
  · intro x i v
    rw [ha,D.wires_eq L hf hG s]
    exact congrFun (P.rightShear_split (fun q => x (i,q.1,q.2))) v

end QLDPCEncoding.PivotPattern
