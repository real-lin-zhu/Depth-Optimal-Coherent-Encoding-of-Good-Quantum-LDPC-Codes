import QLDPCEncoding.PortCharge

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination BinaryAddress TailEvaluation AdditiveFFT FastLine TailProjection InverseListing

variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [Fintype I] (rows : Fin r ≃ I) (xo : Fin q ≃ X)

local notation "G" => Binary T.size × X

def kernelWord (w : ℕ) (p : (I × X) × Binary T.size) : Counted (List Bool) :=
  let i := rows.symm p.1.1
  let j := xo.symm p.1.2
  let a := BinaryAddress.combine w (digits w q) (digits w i.val) (digits w j.val)
  let y := coefficients w p.2.toAdd
  let t := BinaryAddress.combine w (digits w (2^T.size)) a.value y.value
  ⟨t.value,a.work+y.work+t.work+4*w⟩

theorem kernelWord_spec (w : ℕ) (p : (I × X) × Binary T.size)
    (hw : r*q*2^T.size ≤ 2^w) :
    let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
    let e := kernelEnum jo (Equiv.refl _) (maskOrder T.size)
    let t := kernelWord T rows xo w p
    t.value = digits w (e.symm p).val ∧ t.work ≤ 25*(1+w)^2 := by
  intro jo e t
  let i := rows.symm p.1.1
  let j := xo.symm p.1.2
  let y := finFunctionFinEquiv p.2.toAdd
  have hy : ((maskEnum (Equiv.refl (Fin T.size))).trans (maskOrder T.size)).symm p.2 = y := by
    apply ((maskEnum (Equiv.refl (Fin T.size))).trans (maskOrder T.size)).injective
    rw [Equiv.apply_symm_apply]
    have hz := maskWord y
    rw [unpack_digits] at hz
    change p.2 = maskOrder T.size (maskEnum (Equiv.refl _) y)
    rw [← hz]
    exact congrArg Multiplicative.ofAdd (finFunctionFinEquiv.symm_apply_apply p.2.toAdd).symm
  have he : (e.symm p).val = (finProdFinEquiv (finProdFinEquiv (i,j),y)).val := by
    change (finProdFinEquiv (jo.symm p.1,
      ((maskEnum (Equiv.refl (Fin T.size))).trans (maskOrder T.size)).symm p.2)).val = _
    rw [hy]
    rfl
  obtain ⟨ha,ba⟩ := combine_spec i j w ((Nat.le_mul_of_pos_right _ Nat.one_le_two_pow).trans hw)
  obtain ⟨hb,bb⟩ := combine_spec (finProdFinEquiv (i,j)) y w hw
  have hc : (coefficients w p.2.toAdd).value = digits w y.val := coefficients_spec _ _
  unfold t kernelWord
  dsimp only
  rw [hc,he]
  unfold i j at ha ba hb bb
  rw [ha,hb]
  change _ ∧ _ + (3*w+1) + _ + _ ≤ _
  exact ⟨rfl,by nlinarith⟩

def backwardPort (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (w : ℕ) (p : I × G) : Counted (List Bool) := do
  let z ← backwardAt o edges T b I ar p
  kernelWord T rows xo w z

include h in
theorem backwardPort_spec (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (w : ℕ) (hw : r*q*2^T.size ≤ 2^w) (p : I × G) :
    letI := (binaryOps o edges T).group b
    let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
    let e := (kernelEnum jo (Equiv.refl _) (maskOrder T.size)).trans (meteredLayout o edges T h b I ar)
    let t := backwardPort o edges T b rows xo ar w p
    t.value = digits w (e.symm p).val ∧ t.work ≤ 2*ar.limit+25*(1+w)^2 := by
  let _ := (binaryOps o edges T).group b
  obtain ⟨he,hc⟩ := kernelWord_spec T rows xo w (backwardAt o edges T b I ar p).value hw
  exact ⟨he,Nat.add_le_add (backwardAt_spec o edges T h b I ar p).2 hc⟩

end QLDPCEncoding.AddressOps.Edge
