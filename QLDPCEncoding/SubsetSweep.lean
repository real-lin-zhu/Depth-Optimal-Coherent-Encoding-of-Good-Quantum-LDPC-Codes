import QLDPCEncoding.SubsetAddresses

namespace QLDPCEncoding.TailEvaluation
open TailProjection AdditiveFFT

variable {n : ℕ}

/-- Apply a list of numeric control and target pairs. Out-of-range
records are rejected before reading either location. -/
def executePairs : List (ℕ × ℕ) → Vector Bit n → Option (Vector Bit n)
  | [], a => some a
  | (i,j)::gs, a =>
    if hi : i < n then
      if hj : j < n then executePairs gs (a.set j (a[j]+a[i]))
      else none
    else none

theorem executePairs_eq {W : Type} (e : W ≃ Fin n)
    (gs : List (CNOT W)) (a : Vector Bit n) :
    executePairs (gs.map fun g => ((e g.control).val,(e g.target).val)) a =
      some (sweep e gs a) := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,executePairs,dif_pos (e g.control).isLt,dif_pos (e g.target).isLt,ih]
    rfl

def numericPass (d : ℕ) (a : Vector Bit (2^d)) : Counted (Option (Vector Bit (2^d))) := do
  let ls ← numericTransform d
  (⟨executePairs ls.flatten a,ls.flatten.length*(8*d+10)⟩ : Counted _)

variable {I : Type} [Fintype I] [DecidableEq I] (v : Fin (Fintype.card I) ≃ I)

theorem numericPass_spec (u : Bits (Finset I)) :
    let d := Fintype.card I
    let a := Vector.ofFn fun i => u ((maskIndex v).symm i)ᶜ
    let z := numericPass d a
    z.value = some (cacheTable v u).value ∧
    z.work ≤ d*(1+(d+1)+2^d*(8*d+9))+d*2^d*(8*d+10) := by
  intro d a z
  unfold z numericPass d
  simp only [Counted.bind_value,Counted.bind_work,numericTransform_eq v,
    executePairs_eq,List.length_map]
  refine ⟨rfl,Nat.add_le_add (numericTransform_work _) (Nat.mul_le_mul_right _ ?_)⟩
  rw [prefixLayers,CNOT.embedLayers_gateCount]
  exact (numberedTransform_spec _).2.2.1

theorem maskIndex_compl (s : Finset I) :
    maskIndex v sᶜ = (maskIndex v s).rev := by
  let e := maskIndex v
  let f : I ↪ ℕ := v.symm.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have hs (t : Finset I) : (e t).val + (e tᶜ).val = (e Finset.univ).val := by
    change (∑ i ∈ t.map f, 2^i)+(∑ i ∈ tᶜ.map f, 2^i) =
      ∑ i ∈ Finset.univ.map f, 2^i
    simp only [Finset.sum_map]
    exact Finset.sum_add_sum_compl _ _
  have hp : 0 < 2^Fintype.card I := by positivity
  let last : Fin (2^Fintype.card I) := ⟨2^Fintype.card I-1,by omega⟩
  have h := hs (e.symm last)
  rw [Equiv.apply_symm_apply] at h
  have hu := (e Finset.univ).isLt
  apply Fin.ext
  change (e sᶜ).val = (e s).rev.val
  rw [Fin.val_rev]
  have := hs s
  have hl : last.val = 2^Fintype.card I-1 := rfl
  rw [hl] at h
  omega

theorem numericPass_reversed (u : Bits (Finset I)) :
    let a := Vector.ofFn fun i => u ((maskIndex v).symm i.rev)
    let d := Fintype.card I
    (numericPass d a).value = some (cacheTable v u).value ∧
    (numericPass d a).work ≤ d*(1+(d+1)+2^d*(8*d+9))+d*2^d*(8*d+10) := by
  have he (i : Fin (2^Fintype.card I)) :
      (maskIndex v).symm i.rev = ((maskIndex v).symm i)ᶜ := by
    apply (maskIndex v).injective
    rw [maskIndex_compl,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simpa only [he] using numericPass_spec v u

end QLDPCEncoding.TailEvaluation
