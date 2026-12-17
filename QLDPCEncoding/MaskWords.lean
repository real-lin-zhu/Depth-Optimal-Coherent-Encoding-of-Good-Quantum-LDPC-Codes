import QLDPCEncoding.MaskPath
import QLDPCEncoding.PortWords
import QLDPCEncoding.OptionalQuery

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation BinaryAddress LabelQuery

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (e : Fin m ≃ I)

/-- Recover the low bits from the mask itself in the supplied variable order. -/
def maskWord (s : Finset I) : Counted (List Bool) :=
  ⟨(List.finRange m).map (fun i => decide (e i ∈ s)),m*(m+3)+1⟩

theorem maskWord_spec (s : Finset I) :
    (maskWord e s).value = digits m (maskNumber e s) := by
  have he : m = Fintype.card I := (Fintype.card_fin m).symm.trans (Fintype.card_congr e)
  revert e
  rw [he]
  intro v
  have h := maskPath_spec v s false
  simp only [maskPath,Bool.false_xor,Bool.false_eq_true,if_false] at h
  exact h

def extendMask (w : ℕ) (s : Finset I) : Counted (List Bool) :=
  let z := maskWord e s
  ⟨z.value ++ List.replicate (w-m) false,z.work+w⟩

theorem extendMask_spec {w : ℕ} (hw : m ≤ w) (s : Finset I) :
    (extendMask e w s).value = digits w (maskNumber e s) ∧
    (extendMask e w s).work ≤ 3*(1+w)^2 := by
  simp only [extendMask,maskWord_spec,padWord hw (show maskNumber e s < 2^m from
    ((WireTag.masks e).encode s).isLt)]
  refine ⟨trivial,?_⟩
  dsimp only [maskWord]
  nlinarith

variable {E : Finset (Finset I)}

def supportWord : Option E → Counted (List Bool)
  | none => ⟨digits (m+1) 0,m+1⟩
  | some s =>
    let r := extendMask e (m+1) s.val
    let t := increment r.value
    ⟨t.value,r.work+t.work⟩

theorem supportWord_spec (i : Option E) :
    let n := paddedKey (EvaluationLayers.support e E).code i
    n < 2^(m+1) ∧ (supportWord e i).value = digits (m+1) n ∧
    (supportWord e i).work ≤ 8*(1+m)^2 := by
  cases i with
  | none =>
    exact ⟨by change 0 < _; positivity,rfl,by change m+1 ≤ _; nlinarith⟩
  | some s =>
    have hn : maskNumber e s.val < 2^m := ((WireTag.masks e).encode s.val).isLt
    obtain ⟨he,_⟩ := extendMask_spec e (Nat.le_succ m) s.val
    obtain ⟨ha,hc⟩ := increment_spec (m+1) (maskNumber e s.val)
    simp only [supportWord,he,ha]
    refine ⟨?_,rfl,?_⟩
    · change maskNumber e s.val + 1 < _
      rw [pow_succ]
      omega
    · dsimp only [extendMask,maskWord]
      nlinarith

end QLDPCEncoding.AdditiveFFT
