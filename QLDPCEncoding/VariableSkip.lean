import QLDPCEncoding.AddressDifference
import QLDPCEncoding.DegreeOrder

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation BinaryAddress

/-- Convert a residual variable index to or from the parent order.
The excluded position and the supplied index are binary words. -/
def skipVariable (w : ℕ) (back : Bool) (excluded index : List Bool) : Counted (List Bool) :=
  let h := subtractBits index excluded false
  let a := digits w 1
  let z := if back then Prod.snd <$> subtractBits index a false
    else plus index a false
  ⟨if h.value.1 then index else z.value,h.work+z.work+2*w⟩

variable {n : ℕ}

theorem skipVariable_spec (w : ℕ) (hw : n+1 ≤ 2^w) (p : Fin (n+1)) (i : Fin n) :
    let f := skipVariable w false (digits w p.val) (digits w i.val)
    let b := skipVariable w true (digits w p.val) (digits w (p.succAbove i).val)
    f.value = digits w (p.succAbove i).val ∧ b.value = digits w i.val ∧
      f.work+b.work ≤ 44*w+4 := by
  have hp := p.isLt.trans_le hw
  have hi : i.val < 2^w := by omega
  have hj := (p.succAbove i).isLt.trans_le hw
  obtain ⟨hf,_,hc⟩ := zone_spec w i.val p.val hi hp
  obtain ⟨hb,_,hd⟩ := zone_spec w (p.succAbove i).val p.val hj hp
  obtain ⟨ha,he⟩ := plus_spec w i.val 1 false
  obtain ⟨_,hs,ht⟩ := zone_spec w (p.succAbove i).val 1 hj (by omega)
  simp only [skipVariable,Bool.false_eq_true,if_false,if_true,Counted.map_work,
    Counted.map_value,hf,hb,hc,hd,he,ht,ha,Bool.toNat_false,add_zero,decide_eq_true_eq]
  by_cases h : i.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p i h]
    change i.val < p.val at h
    simp only [Fin.val_castSucc,if_pos h]
    exact ⟨trivial,trivial,by omega⟩
  · have hh := Fin.succAbove_of_le_castSucc p i (le_of_not_gt h)
    rw [hh] at hs ⊢
    change ¬ i.val < p.val at h
    have hh₁ : ¬ i.succ.val < p.val := by rw [Fin.val_succ]; omega
    have hh₂ : 1 ≤ i.succ.val := by rw [Fin.val_succ]; omega
    rw [if_neg h,if_neg hh₁,hs hh₂]
    exact ⟨rfl,by simp,by omega⟩

variable {P : Type} [DecidableEq P]

theorem withoutIndex_bits (w : ℕ) (hw : n+1 ≤ 2^w)
    (e : Fin (n+1) ≃ P) (x : P) (j : {y : P // y ≠ x}) :
    let i := (withoutIndex e x).symm j
    let p := digits w (e.symm x).val
    let f := skipVariable w false p (digits w i.val)
    let b := skipVariable w true p (digits w (e.symm j.val).val)
    f.value = digits w (e.symm j.val).val ∧ b.value = digits w i.val ∧
      f.work+b.work ≤ 44*w+4 := by
  obtain ⟨i,rfl⟩ := (withoutIndex e x).surjective j
  dsimp only
  rw [Equiv.symm_apply_apply]
  have he : e.symm (withoutIndex e x i).val = (e.symm x).succAbove i :=
    e.symm_apply_apply _
  rw [he]
  exact skipVariable_spec w hw _ _

end QLDPCEncoding.AdditiveFFT
