import QLDPCEncoding.Lines

/-!
# The labelled faces and line endpoint maps

The two moved views use both an address translation and the inverse
label. Repeated group elements stay distinct at the level of labels.
-/

namespace QLDPCEncoding

variable {A B C D G : Type*} [Group G]

structure PairedLabels (A G : Type*) [Group G] where
  generator : A → G
  inverse : Equiv.Perm A
  involutive : Function.Involutive inverse
  different : ∀ a, inverse a ≠ a
  generator_inverse : ∀ a, generator (inverse a) = (generator a)⁻¹

namespace PairedLabels

def leftView (L : PairedLabels A G) : Equiv.Perm (A × G) where
  toFun p := (L.inverse p.1, L.generator p.1 * p.2)
  invFun p := (L.inverse p.1, L.generator p.1 * p.2)
  left_inv p := by simp [L.involutive p.1, L.generator_inverse, ← mul_assoc]
  right_inv p := by simp [L.involutive p.1, L.generator_inverse, ← mul_assoc]

def rightView (R : PairedLabels B G) : Equiv.Perm (B × G) where
  toFun p := (R.inverse p.1, p.2 * R.generator p.1)
  invFun p := (R.inverse p.1, p.2 * R.generator p.1)
  left_inv p := by simp [R.involutive p.1, R.generator_inverse, mul_assoc]
  right_inv p := by simp [R.involutive p.1, R.generator_inverse, mul_assoc]

/-- The labelled corner table after choosing whether each direction moves. -/
def corner (L : PairedLabels A G) (R : PairedLabels B G) (left right : Bool)
    (p : Face A B G) : Face A B G :=
  (if left then L.inverse p.1 else p.1,
    if right then R.inverse p.2.1 else p.2.1,
    (if left then L.generator p.1 else 1) * p.2.2 *
      (if right then R.generator p.2.1 else 1))

theorem corner_involutive (L : PairedLabels A G) (R : PairedLabels B G) (l r : Bool) :
    Function.Involutive (corner L R l r) := by
  rintro ⟨a, b, g⟩
  cases l <;> cases r <;> simp [corner, L.involutive a, R.involutive b,
    L.generator_inverse, R.generator_inverse, mul_assoc]

variable [Fintype A] [Fintype B]

/-- (A_0) and (A_1) of Section 2.2. -/
def leftEndpoint (L : PairedLabels A G) (F : Matrix C A Bit) :
    Bool → (Line A G →ₗ[Bit] Line C G)
  | false => blockLine fun c a => F c a • 1
  | true => blockLine fun c a => F c (L.inverse a) • leftShift (L.generator a)

/-- (B_0) and (B_1) of Section 2.2. -/
def rightEndpoint (R : PairedLabels B G) (J : Matrix D B Bit) :
    Bool → (Line B G →ₗ[Bit] Line D G)
  | false => blockLine fun d b => J d b • 1
  | true => blockLine fun d b => J d (R.inverse b) • rightShift (R.generator b)

theorem leftEndpoint_shifted_apply (L : PairedLabels A G) (F : Matrix C A Bit)
    (x : Line A G) (c : C) (g : G) :
    leftEndpoint L F true x (c, g) =
      ∑ a, F c (L.inverse a) * x (a, (L.generator a)⁻¹ * g) := rfl

theorem rightEndpoint_shifted_apply (R : PairedLabels B G) (J : Matrix D B Bit)
    (x : Line B G) (d : D) (g : G) :
    rightEndpoint R J true x (d, g) =
      ∑ b, J d (R.inverse b) * x (b, g * (R.generator b)⁻¹) := rfl

end PairedLabels

end QLDPCEncoding
