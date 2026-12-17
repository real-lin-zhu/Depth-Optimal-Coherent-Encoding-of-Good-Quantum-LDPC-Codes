import QLDPCEncoding.ColumnScale
import QLDPCEncoding.ProjectedLength

namespace QLDPCEncoding.FastLine

def columnCharge (q len price : ℕ) :=
  q*(1+Nat.log 2 q)^5*((1+4*(1+len*(32*(3*Nat.log 2 q+1+1)^2+2*price+5)))+(4*price+8)+1050)

theorem columnCharge_mono {q n l s p b : ℕ} (hq : q ≤ n) (hl : l ≤ s) (hp : p ≤ b) :
    columnCharge q l p ≤ columnCharge n s b := by
  unfold columnCharge
  have := Nat.log_monotone (b := 2) hq
  gcongr

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine AdditiveFFT InverseListing
variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X)

local notation "G" => Binary T.size × X

def coefficientScan (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (ts : List (TranslationTerm I I G)) :=
  letI := (binaryOps o edges T).group b
  let go := addressOrder T xo
  let order := finProdFinEquiv.symm.trans (rows.prodCongr go)
  let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
  numericConstants jo order rows ar (placed o.unit ar) ts q (columnWidth r q T.size)

theorem coefficientScan_spec (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (ts : List (TranslationTerm I I G)) (pr : 0 < r) (pq : 0 < q) (hr : r ≤ T.size) (hq : q ≤ T.size) :
    letI := (binaryOps o edges T).group b
    let go := addressOrder T xo
    let order := finProdFinEquiv.symm.trans (rows.prodCongr go)
    let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
    let t := coefficientScan o edges T b rows xo ar ts
    t.value = some (grouped jo (layout o edges T h b I) (maskOrder T.size)
      order rows (columns order rows ts (periods r q)).value) ∧
    t.work ≤ columnCharge (2^T.size*q) ts.length ar.limit := by
  let _ := (binaryOps o edges T).group b
  intro go order jo t
  obtain ⟨he,hb⟩ := numericConstants_spec jo order rows ar (placed o.unit ar) ts q
    (columnWidth r q T.size)
  obtain ⟨hv,hw⟩ := constants_spec jo order rows ar (placed o.unit ar) ts
    (layout o edges T h b I) (maskOrder T.size) (placed_spec o edges T h b ar)
    q (columnWidth r q T.size) pr pq hr hq rfl
  refine ⟨he.trans hv,hb.trans ?_⟩
  have hj : Fintype.card (I × X) = r*q :=
    (Fintype.card_congr (finProdFinEquiv.symm.trans (rows.prodCongr xo)).symm).trans
      (Fintype.card_fin _)
  apply (Nat.add_le_add_right hw _).trans
  rw [hj]
  apply (Nat.add_le_add (constantsBudget_le ts.length ar.limit hr hq) (transformBudget_le hr hq)).trans
  have hm : T.size ≤ Nat.log 2 (2^T.size*q) :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_right _ pq)
  rw [← Nat.mul_add,Nat.add_assoc _ 1000 50]
  unfold columnCharge
  gcongr

end QLDPCEncoding.AddressOps.Edge
