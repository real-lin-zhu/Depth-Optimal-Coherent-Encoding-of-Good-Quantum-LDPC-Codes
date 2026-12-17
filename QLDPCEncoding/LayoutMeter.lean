import QLDPCEncoding.ColumnCalls

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination InverseListing

variable {X A : Type} {n : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
    (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful) (I : Type)
local notation "G" => Binary T.size × X

def forwardAt (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (p : (I × X) × Binary T.size) : Counted (I × G) :=
  letI := (binaryOps o edges T).group b
  Prod.mk p.1.1 <$> ar.mul (1,p.1.2) (p.2,o.unit)

def backwardAt (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (p : I × G) : Counted ((I × X) × Binary T.size) :=
  letI := (binaryOps o edges T).group b
  (fun y => ((p.1,p.2.2),y.1)) <$> offset ar (1,p.2.2) p.2

include h in
theorem forwardAt_spec (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (p : (I × X) × Binary T.size) :
    letI := (binaryOps o edges T).group b
    let t := forwardAt o edges T b I ar p
    t.value = layout o edges T h b I p ∧ t.work ≤ ar.limit := by
  let _ := (binaryOps o edges T).group b
  obtain ⟨he,hw⟩ := ar.product (1,p.1.2) (p.2,o.unit)
  exact ⟨congrArg (Prod.mk p.1.1) he,hw⟩

include h in
theorem backwardAt_spec (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (p : I × G) :
    letI := (binaryOps o edges T).group b
    let t := backwardAt o edges T b I ar p
    t.value = (layout o edges T h b I).symm p ∧ t.work ≤ 2*ar.limit := by
  let _ := (binaryOps o edges T).group b
  obtain ⟨he,hw⟩ := offset_spec ar (1,p.2.2) p.2
  exact ⟨congrArg (fun y : G => ((p.1,p.2.2),y.1)) he,hw⟩

include h in
def meteredLayout (ar : letI := (binaryOps o edges T).group b; Arithmetic G) :
    (I × X) × Binary T.size ≃ I × G where
  toFun p := (forwardAt o edges T b I ar p).value
  invFun p := (backwardAt o edges T b I ar p).value
  left_inv p := by
    dsimp only
    rw [(backwardAt_spec o edges T h b I ar _).1,(forwardAt_spec o edges T h b I ar _).1]
    exact Equiv.symm_apply_apply _ _
  right_inv p := by
    dsimp only
    rw [(forwardAt_spec o edges T h b I ar _).1,(backwardAt_spec o edges T h b I ar _).1]
    exact Equiv.apply_symm_apply _ _

theorem meteredLayout_eq (ar : letI := (binaryOps o edges T).group b; Arithmetic G) :
    meteredLayout o edges T h b I ar = layout o edges T h b I := by
  ext1 p
  exact (forwardAt_spec o edges T h b I ar p).1

end QLDPCEncoding.AddressOps.Edge
