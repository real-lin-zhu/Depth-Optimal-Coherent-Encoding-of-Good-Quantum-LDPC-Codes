import QLDPCEncoding.RoutedFace
import QLDPCEncoding.PivotDirectory

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT FastLine TailProjection
variable {I J B P : Type} [Fintype I] [Fintype J] [Fintype B] [Nonempty B] [Fintype P]
    (lines : Fin (Fintype.card B) ≃ B) (left : Fin (Fintype.card I) ≃ I)
    (right : Fin (Fintype.card J) ≃ J) (e : B × (I ⊕ J) ≃ P)
    (xs : EdgeList I J) (a : TailImage J)

theorem placed_cost {ls} (hl : placeLines lines left right e xs a = some ls)
    (w : ℕ) (hw : Nat.clog 2 (ls.flatten.length + Fintype.card P) ≤ w) :
    let L := orderedRead xs (WireOrder.numbered right).toVisitOrder a.2
    slots a ≤ Fintype.card P ∧
    scheduleCost (B := B) left right w a.1.order L ≤
      64*Fintype.card B*(1+Fintype.card P+ls.flatten.length+ls.length+FastLine.visits a)*(1+w)^2 := by
  unfold placeLines at hl
  split at hl
  · rename_i fit
    cases hl
    intro L
    let step := fun b => CNOT.embedLayers (linePlace lines left right a.1.address.symm fit e b) L
    have counts (s : List B) : (s.flatMap step).flatten.length = s.length*L.flatten.length ∧
        (s.flatMap step).length = s.length*L.length := by
      induction s with
      | nil => simp
      | cons b s ih =>
        simp only [List.flatMap_cons,List.flatten_append,List.length_append,ih.1,ih.2,
          List.length_cons,Nat.succ_mul,step,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth]
        omega
    have hb : 0 < Fintype.card B := Fintype.card_pos
    have hN : Fintype.card P =
        Fintype.card B*(Fintype.card I+Fintype.card J) := by
      rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_sum]
    have hs : (tags left right a.1.order).size ≤ Fintype.card P := by
      rw [hN,(tag_cost _ _ _).1]
      have he : (Fintype.card B-1)*(Fintype.card I+Fintype.card J)+
          (Fintype.card I+Fintype.card J) = Fintype.card B*(Fintype.card I+Fintype.card J) := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hb]
      unfold AdditiveFFT.Bank.carrier at fit
      omega
    have hl : (sites lines).length = Fintype.card B := by simp [sites]
    obtain ⟨hg,hd⟩ := counts (sites lines)
    rw [hl] at hg hd
    have h₁ : L.flatten.length ≤ ((sites lines).flatMap step).flatten.length :=
      (Nat.le_mul_of_pos_left _ hb).trans_eq hg.symm
    have h₂ : L.length ≤ ((sites lines).flatMap step).length :=
      (Nat.le_mul_of_pos_left _ hb).trans_eq hd.symm
    constructor
    · rw [slots_eq]
      rw [(tag_cost _ _ _).1] at hs
      exact le_trans (Nat.le_add_left _ _) hs
    · have ht := scheduleCost_le left right w a.1.order fit L
        ((Nat.clog_le_of_le_pow ((Nat.add_le_add h₁ hs).trans (Nat.le_pow_clog (by decide) _))).trans hw)
      rw [← hN] at ht
      exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂) _)))
  · contradiction

end QLDPCEncoding.SparseReadout
