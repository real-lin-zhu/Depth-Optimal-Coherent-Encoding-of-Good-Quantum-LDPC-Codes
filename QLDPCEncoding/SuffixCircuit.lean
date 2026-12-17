import QLDPCEncoding.RowMap

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
variable {R T U : Type} [DecidableEq U] (assign : R → U) (S : Finset U)

/-- The omitted variable of each row determines the residual wires
that actually occur at this suffix. -/
abbrev Children := T ⊕ {i : R // assign i ∉ S}

variable (C : Bits T →ₗ[Bit] Bits R) (A : Bits R →ₗ[Bit] Bits T)

def childrenMap : Bits R →ₗ[Bit] Bits (Children (T := T) assign S) where
  toFun x := Sum.elim (A x) (fun i => x i.val + C (A x) i.val)
  map_add' x y := by
    funext i
    cases i <;> simp [add_add_add_comm]
  map_smul' a x := by
    funext i
    cases i <;> simp [mul_add]

def residualValue (v : Bits (Children (T := T) assign S)) (i : R) : Bit :=
  if h : assign i ∉ S then v (.inr ⟨i,h⟩) else 0

theorem childrenRun (hA : ∀ x i, assign i ∈ S → C (A x) i = x i) (x : Bits R) :
    let v := childrenMap assign S C A x
    v ∘ Sum.inl = A x ∧ residualValue assign S v = x + C (A x) := by
  intro v
  refine ⟨rfl,?_⟩
  funext i
  by_cases h : assign i ∈ S
  · simp [residualValue,h,hA x i h,binary_add_self]
  · simp [residualValue,h,v,childrenMap]

end
end QLDPCEncoding.AdditiveFFT
