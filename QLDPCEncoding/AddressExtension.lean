import QLDPCEncoding.AddressBasis
import QLDPCEncoding.ExtensionArithmetic
import QLDPCEncoding.ExtensionWalk

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination CayleyEdgeCoordinates

variable {A C X H : Type} {n m : ℕ} (o : AddressOps X)
    (edges : Fin n ≃ A × X) (checks : Fin m ≃ Bool × C × X)
    (v : A → X) (P : Matrix C A Bit)

/-- Only a vector of kernel coefficients and a quotient address are
stored. Products use the action matrix indexed by the left address. -/
abbrev Pair (T : State n) (X : Type) := Bits (Fin T.size) × X

def liftOps (T : State n) : AddressOps (Pair T X) where
  unit := (0,o.unit)
  mul x y :=
    let z := multiplyAdd (action o edges T x.2) x.1 y.1
    (fun i => z.value[i],o.mul x.2 y.2)
  inv x :=
    let u := o.inv x.2
    let z := multiplyAdd (action o edges T u) 0 x.1
    (fun i => z.value[i],u)

def liftedLabel (T : State n) (k : Bool × Bool × A) : Pair T X :=
  if k.1 then
    if k.2.1 then (label o edges T k.2.2,o.unit) else (0,v k.2.2)
  else (0,o.unit)

variable [DecidableEq X] [Group H] [DecidableEq H] [Fintype H] [Fintype A] [DecidableEq A]
    (e : X ≃ H) (s : A → H)

local notation "E" => edgeOrder edges e
local notation "Ck" => checkOrder checks e
local notation "T₀" => table E Ck s P
local notation "G" => CayleyEdgeExtension s (Matrix.toLin' P)
local notation "D" => extensionEquiv E Ck s P

def encode : G ≃ Pair T₀ X :=
  (D).trans ((Equiv.refl _).prodCongr e.symm)

local notation "F" => encode edges checks P e s

theorem action_eq (ho : o.Models e) (x : X) :
    action o edges T₀ x = shiftMatrix E Ck s P (e x) := by
  ext i j
  exact action_spec o edges e ho T₀ x i j

theorem encode_mul (ho : o.Models e) (g h : G) :
    F (g*h) = (liftOps o edges T₀).mul (F g) (F h) := by
  change ((D (g*h)).1,e.symm (D (g*h)).2) = _
  rw [extensionEquiv_mul]
  apply Prod.ext
  · dsimp only [liftOps]
    rw [multiplyAdd_value,action_eq o edges checks P e s ho]
    rw [show e (F g).2 = g.right from e.apply_symm_apply g.right]
    rfl
  · apply e.injective
    change e (e.symm (g.right*h.right)) = e (o.mul (e.symm g.right) (e.symm h.right))
    rw [ho.mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem encode_inv (ho : o.Models e) (g : G) :
    F g⁻¹ = (liftOps o edges T₀).inv (F g) := by
  change ((D g⁻¹).1,e.symm (D g⁻¹).2) = _
  rw [extensionEquiv_inv]
  apply Prod.ext
  · dsimp only [liftOps]
    rw [multiplyAdd_value,zero_add,action_eq o edges checks P e s ho,ho.inv]
    rw [show e (F g).2 = g.right from e.apply_symm_apply g.right]
    rfl
  · apply e.injective
    change e (e.symm g.right⁻¹) = e (o.inv (e.symm g.right))
    rw [ho.inv,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem encode_unit (ho : o.Models e) : F 1 = (0,o.unit) := by
  change ((0 : Bits (Fin (T₀).size)),e.symm 1) = _
  rw [← ho.unit,Equiv.symm_apply_apply]

theorem encode_label (ho : o.Models e) (hv : ∀ a, e (v a) = s a) (k : Bool × Bool × A) :
    F (cayleyExtensionLazyGenerator s (Matrix.toLin' P) k) = liftedLabel o edges v T₀ k := by
  unfold cayleyExtensionLazyGenerator liftedLabel
  split
  · split
    · apply Prod.ext
      · funext i
        change dualCoordinates E Ck s P (cayleyEdgeEvaluation s (Matrix.toLin' P) k.2.2 1) i =
          label o edges T₀ k.2.2 i
        exact (dualCoordinates_evaluation E Ck s P (k.2.2,1) i).trans
          (label_spec o edges e ho T₀ k.2.2 i).symm
      · change e.symm 1 = o.unit
        rw [← ho.unit,Equiv.symm_apply_apply]
    · change ((0 : Bits (Fin (T₀).size)),e.symm (s k.2.2)) = _
      rw [← hv,Equiv.symm_apply_apply]
  · exact encode_unit o edges checks P e s ho

/-- One extension step, including the lazy switch and translation
generators. The computed basis determines the new address width. -/
theorem lift_models (ho : o.Models e) (hv : ∀ a, e (v a) = s a) :
    let T := basis o edges checks v P
    ∃ d : Pair T X ≃ G, (liftOps o edges T).Models d ∧
      ∀ k, d (liftedLabel o edges v T k) = cayleyExtensionLazyGenerator s (Matrix.toLin' P) k := by
  rw [basis_spec o edges checks v P e s ho hv]
  refine ⟨(F).symm,⟨?_,?_,?_⟩,?_⟩
  · exact (F).symm_apply_eq.mpr (encode_unit o edges checks P e s ho).symm
  · intro x y
    apply (F).injective
    rw [Equiv.apply_symm_apply,encode_mul o edges checks P e s ho,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · intro x
    apply (F).injective
    rw [Equiv.apply_symm_apply,encode_inv o edges checks P e s ho,Equiv.apply_symm_apply]
  · intro k
    exact (F).symm_apply_eq.mpr (encode_label o edges checks v P e s ho hv k).symm

end QLDPCEncoding.AddressOps.Edge
