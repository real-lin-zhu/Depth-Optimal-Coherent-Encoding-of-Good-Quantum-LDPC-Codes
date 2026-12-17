import QLDPCEncoding.PortSplit
import QLDPCEncoding.EndpointCall

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination BinaryAddress TailEvaluation AdditiveFFT
variable {X I : Type} {n r q : ℕ} (T : State n)
    [Fintype X] [Fintype I] (rows : Fin r ≃ I) (xo : Fin q ≃ X)

def portPairs : Fin (Fintype.card (I × X)) ≃ Fin r × Fin q :=
  (finCongr (by
    have h := Fintype.card_congr (rows.prodCongr xo).symm
    simpa using h)).trans finProdFinEquiv.symm

def packPort (w : ℕ) (i : Fin r × Fin q) (y : Binary T.size) : Counted (List Bool) :=
  let u := coefficients w y.toAdd
  let a := BinaryAddress.combine w (digits w q) u.value (digits w i.2.val)
  let b := BinaryAddress.combine w (digits w (2^T.size*q)) (digits w i.1.val) a.value
  ⟨b.value,u.work+a.work+b.work+4*w⟩

theorem packPort_spec (w : ℕ) (i : Fin r × Fin q) (y : Binary T.size)
    (hw : r*(2^T.size*q) ≤ 2^w) :
    let t := packPort T w i y
    t.value = digits w ((endpointOrder T rows xo).symm (rows i.1,y,xo i.2)).val ∧
      t.work ≤ 25*(1+w)^2 := by
  have hr : 0 < r := i.1.pos
  have hu := (Nat.le_mul_of_pos_left (2^T.size*q) hr).trans hw
  let j := finFunctionFinEquiv y.toAdd
  obtain ⟨ha,ba⟩ := combine_spec j i.2 w hu
  obtain ⟨hb,bb⟩ := combine_spec i.1 (finProdFinEquiv (j,i.2)) w hw
  have he : ((endpointOrder T rows xo).symm (rows i.1,y,xo i.2)).val =
      (finProdFinEquiv (i.1,finProdFinEquiv (j,i.2))).val := by
    change (finProdFinEquiv (rows.symm (rows i.1),finProdFinEquiv
      (j,xo.symm (xo i.2)))).val = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hz : (coefficients w y.toAdd).value = digits w j.val := coefficients_spec w y.toAdd
  simp only [packPort,hz,he]
  change _ ∧ (3*w+1)+
    (BinaryAddress.combine w (digits w q) (digits w j.val) (digits w i.2.val)).work + _ + _ ≤ _
  rw [ha,hb]
  exact ⟨rfl,by nlinarith⟩

end QLDPCEncoding.AddressOps.Edge
