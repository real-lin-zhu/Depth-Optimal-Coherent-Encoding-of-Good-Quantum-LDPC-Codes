import QLDPCEncoding.TailMatrices
import QLDPCEncoding.OrderedZeta

namespace QLDPCEncoding.TailProjection
noncomputable section
open Finset TailEvaluation QEC.Coding AdditiveFFT
variable {I : Type} [Fintype I] [DecidableEq I]
  (E : Finset (Finset I)) (h : ClosedBelow E)

theorem zetaSingle (s t : E) :
    zeta E h (Pi.single s 1) t = if s.val ⊆ t.val then 1 else 0 := by
  rw [zetaRun E h _ (Pi.single s.val 1) (fun a => by
    simp [Pi.single_apply])]
  simp [Pi.single_apply]

theorem zetaTranspose (s : E) (x : Bits E) :
    transpose (zeta E h) x s = ∑ t : E, if s.val ⊆ t.val then x t else 0 := by
  let T := zeta E h
  have he := wordPairing_wordLinearMapTranspose (transpose T) (Pi.single s 1) x
  change wordPairing (transpose (transpose T) (Pi.single s 1)) x =
    wordPairing (Pi.single s 1) (transpose T x) at he
  rw [transpose_transpose] at he
  simpa [T,wordPairing_apply,dotProduct,Pi.single_apply,zetaSingle,ite_mul] using he.symm

omit [Fintype I] in
theorem evalSum (x : Bits E) (s : Finset I) :
    evaluation E x s = ∑ t : E, if t.val ⊆ s then x t else 0 := by
  change (∑ u ∈ s.powerset, pad E x u) = _
  have h₁ : (∑ u ∈ s.powerset, pad E x u) =
      ∑ u ∈ E, if u ⊆ s then pad E x u else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subset
    · intro u hu; exact mem_powerset.mpr (mem_filter.mp hu).2
    · intro u hu hn
      simp [pad,show u ∉ E from fun h => hn (mem_filter.mpr ⟨h,mem_powerset.mp hu⟩)]
  rw [h₁,← sum_attach]
  apply sum_congr rfl
  intro u _
  simp [pad,u.property]

theorem dualDual : dual (dual E) = E := by ext; simp [dual]

end

open Finset TailEvaluation QEC.Coding AdditiveFFT
variable {I : Type} [Fintype I] [DecidableEq I]
    (E : Finset (Finset I)) (v : VisitOrder I) (o : VisitOrder E)

def upperLayers (hd : ClosedBelow (dual E)) :=
  let r := dualOrder E o
  let f := flip E
  let b := BorrowedReadout.transposeRows r r (zetaRows hd v r)
  let w := BorrowedReadout.Bank (dual E) (dual E) Empty
  let i : E ↪ Finset I := ⟨Subtype.val,Subtype.val_injective⟩
  CNOT.embedLayers (CleanAddition.padPlacement i)
    (CNOT.embedLayers (f.sumCongr (f.sumCongr (Equiv.refl w))).toEmbedding b)

noncomputable section

theorem upperCircuit (hd : ClosedBelow (dual E)) :
    ∃ A : CleanAddition (evaluation E) (BorrowedReadout.Bank (dual E) (dual E) Empty),
      A.layers.length = 4*(1+2*Fintype.card I)+4 ∧
      A.layers.flatten.length ≤ 4*(E.card+2*(Fintype.card I*E.card))+4*E.card ∧
      Fintype.card (BorrowedReadout.Bank (dual E) (dual E) Empty) = 2*E.card ∧
      A.layers = upperLayers E v o hd := by
  let r := dualOrder E o
  obtain ⟨A,da,ga,ha⟩ := zetaRows_spec hd v r
  obtain ⟨B,gb,db,hb⟩ := BorrowedReadout.orderedTranspose r r A
  let f := flip E
  obtain ⟨gr,dr⟩ := B.reindex_resources f f
  let i : E ↪ Finset I := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨P,dp,gp,hp⟩ := (B.reindex f f).padded i
  let T := (LinearEquiv.funCongrLeft Bit Bit f.symm).toLinearMap.comp
    ((transpose (zeta (dual E) hd)).comp (LinearEquiv.funCongrLeft Bit Bit f).toLinearMap)
  have he : (CleanAddition.padTarget i).comp T = evaluation E := by
    apply LinearMap.ext
    intro x
    funext s
    rw [LinearMap.comp_apply,evalSum]
    by_cases hs : s ∈ E
    · have hx := CleanAddition.padTargetAt i (T x) ⟨s,hs⟩
      change CleanAddition.padTarget i (T x) s = _ at hx
      rw [hx]
      change transpose (zeta (dual E) hd) (x ∘ f) (f.symm ⟨s,hs⟩) = _
      rw [zetaTranspose]
      refine Fintype.sum_equiv f _ _ ?_
      intro t
      change (if sᶜ ⊆ t.val then x (f t) else 0) = if t.valᶜ ⊆ s then x (f t) else 0
      have hh : sᶜ ⊆ t.val ↔ t.valᶜ ⊆ s := by
        simpa only [compl_compl] using (compl_le_compl_iff_le (y := s) (x := t.valᶜ))
      simp only [hh]
    · rw [CleanAddition.padTargetOff _ _ _ (by rintro ⟨t,rfl⟩; exact hs t.property)]
      symm
      apply sum_eq_zero
      intro t _
      rw [if_neg]
      intro ht
      have h₁ : t.valᶜ ∈ dual E := by simp [dual,t.property]
      have h₂ := hd _ h₁ sᶜ (compl_le_compl_iff_le.mpr ht)
      exact hs (by simpa [dual] using h₂)
  rw [← he]
  have hc : Fintype.card (dual E) = E.card := (Fintype.card_congr f).trans (Fintype.card_coe _)
  refine ⟨P,?_,?_,?_,?_⟩
  · rw [dp,dr,db,da]
  · rw [gp,gr,gb,hc]
    rw [show (dual E).card = E.card by simpa using hc] at ga
    omega
  · simp only [BorrowedReadout.Bank,AdditionWires,Fintype.card_sum,hc,Fintype.card_empty]; omega
  · rw [hp]
    simp only [CleanAddition.reindex,hb,ha]
    rfl

end
end QLDPCEncoding.TailProjection
