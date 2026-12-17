import QLDPCEncoding.PortPack
import QLDPCEncoding.WordReindex

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination BinaryAddress TailEvaluation AdditiveFFT FastLine TailProjection InverseListing

variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [Fintype I] (rows : Fin r ≃ I) (xo : Fin q ≃ X)

local notation "G" => Binary T.size × X


def portProgram (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (w : ℕ) (bs : List Bool) : Counted (List Bool) :=
  let src := readPort (portPairs rows xo) T.size w bs
  match src.value with
  | none => ⟨[],src.work⟩
  | some (i,y) =>
    let v := forwardAt o edges T b I ar ((rows i.1,xo i.2),y)
    let z := packPort T w i v.value.2.1
    ⟨z.value,src.work+v.work+z.work⟩

omit [Fintype X] [Fintype I] in
include h in
theorem forward_fixed (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (i : Fin r × Fin q) (y : Binary T.size) :
    letI := (binaryOps o edges T).group b
    let z := forwardAt o edges T b I ar ((rows i.1,xo i.2),y)
    z.value = (rows i.1,z.value.2.1,xo i.2) ∧ z.work ≤ ar.limit := by
  let _ := o.group h
  let _ := (binaryOps o edges T).group b
  have hz := ar.product (1,xo i.2) (y,o.unit)
  simp only [forwardAt,Counted.map_value,Counted.map_work,hz.1]
  refine ⟨?_,hz.2⟩
  change (rows i.1,_,o.mul (xo i.2) o.unit) = _
  rw [show o.mul (xo i.2) o.unit = xo i.2 from mul_one _]
  rfl

include h in
theorem portProgram_spec (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (w : ℕ) (hm : T.size ≤ w) (ha : Fintype.card (I × X) ≤ w)
    (hw : Fintype.card (I × X)*2^T.size ≤ 2^w) :
    letI := (binaryOps o edges T).group b
    NumericRows.PortMap (kernelEnum (cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo)))
      (Equiv.refl _) (maskOrder T.size)) (endpointOrder T rows xo) (layout o edges T h b I)
      w (ar.limit+36*(1+w)^2) (portProgram o edges T b rows xo ar w) := by
  let _ := (binaryOps o edges T).group b
  intro t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  have hh : Fintype.card (I × X) ≤ 2^(w-T.size) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^T.size)
    rw [← pow_add,Nat.sub_add_cancel hm]
    exact hw
  have hc : Fintype.card (I × X) = r*q :=
    by simpa using Fintype.card_congr (portPairs rows xo)
  have hr : r*(2^T.size*q) ≤ 2^w := by
    rw [hc] at hw
    exact (show r*(2^T.size*q) = r*q*2^T.size by ring).trans_le hw
  let z := portPairs rows xo i
  let y := maskOrder T.size (maskEnum (Equiv.refl _) j)
  let u := forwardAt o edges T b I ar ((rows z.1,xo z.2),y)
  obtain ⟨hs,bs⟩ := readPort_spec (portPairs rows xo) w hm hh i j
  obtain ⟨he,be⟩ := forward_fixed o edges T h b rows xo ar z y
  obtain ⟨hp,bp⟩ := packPort_spec T rows xo w z u.value.2.1 hr
  have hx : layout o edges T h b I ((rows z.1,xo z.2),y) =
      (rows z.1,u.value.2.1,xo z.2) :=
    (forwardAt_spec o edges T h b I ar _).1.symm.trans he
  have hv : kernelEnum (cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo)))
      (Equiv.refl _) (maskOrder T.size) (finProdFinEquiv (i,j)) =
        ((rows z.1,xo z.2),y) := by
    unfold kernelEnum
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  simp only [portProgram,hs,hv,hx]
  refine ⟨hp,(Nat.add_le_add (Nat.add_le_add bs be) bp).trans ?_⟩
  nlinarith [Nat.mul_le_mul_right (6*w+6) ha,Nat.mul_le_mul_right (w+1) ha,
    Nat.mul_self_le_mul_self hm]

end QLDPCEncoding.AddressOps.Edge
