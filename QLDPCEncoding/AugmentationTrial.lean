import QLDPCEncoding.RegularLine
import QLDPCEncoding.DegreeCorrection

namespace QLDPCEncoding.DegreeCorrection
noncomputable section
variable {G I : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]

/-- The filtration in the coset representation. I indexes the pivot rows
and cosets together. Each component is a word in the kernel group algebra. -/
def degree (I G : Type) [Group G] [Finite G] (j : ℕ) : Submodule Bit (Line I G) where
  carrier := {x | ∀ i, lineOfCoefficients.symm x i ∈ augmentationIdeal G ^ j}
  zero_mem' := by intro i; rw [map_zero, Pi.zero_apply]; exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy i
    rw [map_add, Pi.add_apply]
    exact Submodule.add_mem _ (hx i) (hy i)
  smul_mem' := by
    intro a x hx i
    rw [map_smul, Pi.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hx i)

omit [DecidableEq I] in
theorem raisesOfReduction (K : Matrix I I (MonoidAlgebra Bit G))
    (hk : K.map (augmentation (E := G)) = 0) :
    Raises (degree I G) (regularLine K) 1 := by
  intro j x hx i
  have hentry (b : I) : K i b ∈ augmentationIdeal G :=
    congrFun (congrFun hk i) b
  change lineOfCoefficients.symm (lineOfCoefficients
    (K.mulVec (lineOfCoefficients.symm x))) i ∈ augmentationIdeal G ^ (j + 1)
  rw [LinearEquiv.symm_apply_apply, Ideal.IsTwoSided.pow_succ]
  exact Submodule.sum_mem _ fun b _ => Ideal.mul_mem_mul (hentry b) (hx b)

omit [DecidableEq I] in
theorem preserves (M : Matrix I I (MonoidAlgebra Bit G)) (j : ℕ)
    (x : Line I G) (hx : x ∈ degree I G j) : regularLine M x ∈ degree I G j := by
  intro i
  change lineOfCoefficients.symm (lineOfCoefficients
    (M.mulVec (lineOfCoefficients.symm x))) i ∈ augmentationIdeal G ^ j
  rw [LinearEquiv.symm_apply_apply]
  exact Submodule.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (hx b)

abbrev reduce (I G : Type) [Group G] [Fintype I] [DecidableEq I] :
    Matrix I I (MonoidAlgebra Bit G) →+* Matrix I I Bit :=
  (augmentation (E := G)).toRingHom.mapMatrix

def liftQuotient (G : Type) [Group G] (B : Matrix I I Bit) :=
  B.map (algebraMap Bit (MonoidAlgebra Bit G))

theorem liftedResidual (U : Matrix I I (MonoidAlgebra Bit G)) (B : Matrix I I Bit)
    (h : reduce I G U * B = 1) :
    Raises (degree I G) (1 + regularLine U * regularLine (liftQuotient G B)) 1 := by
  have hb : reduce I G (liftQuotient G B) = B := by
    ext i j
    exact (augmentation (E := G)).commutes (B i j) |>.trans (by simp)
  have hr : reduce I G (1 + U * liftQuotient G B) = 0 := by
    rw [map_add, map_one, map_mul, hb, h, binary_add_self]
  have he := raisesOfReduction (1 + U * liftQuotient G B) hr
  rw [regularLine_add, regularLine_one, regularLine_mul] at he
  exact he

theorem seedResidual (U : Matrix I I (MonoidAlgebra Bit G)) (p : ℕ)
    (h : reduce I G U ^ p = 1) :
    Raises (degree I G) (1 + regularLine U ^ p) 1 := by
  have hr : reduce I G (1 + U ^ p) = 0 := by
    rw [map_add, map_one, map_pow, h, binary_add_self]
  have he := raisesOfReduction (1 + U ^ p) hr
  change Raises _ (regularLineHom (1 + U ^ p)) 1 at he
  rw [map_add, map_one, map_pow] at he
  exact he

/-- A representative of the low quotient can be chosen both before and
after multiplication by the inverse. No assumption on the middle band is needed. -/
theorem lowSolve (U : (Matrix I I (MonoidAlgebra Bit G))ˣ) (a : ℕ)
    (P : Module.End Bit (Line I G)) (hp : ∀ x, x + P x ∈ degree I G a) (x : Line I G) :
    x + regularLineUnit U (P ((regularLineUnit U).symm (P x))) ∈ degree I G a := by
  let y := (regularLineUnit U).symm (P x)
  have h : regularLineUnit U (y + P y) ∈ degree I G a := preserves U.val a _ (hp y)
  rw [map_add, show regularLineUnit U y = P x from (regularLineUnit U).apply_symm_apply _] at h
  have he := (degree I G a).add_mem (hp x) h
  rw [← add_assoc, add_assoc x (P x), binary_add_self, add_zero] at he
  exact he

theorem highSolve (U : (Matrix I I (MonoidAlgebra Bit G))ˣ) (a : ℕ)
    (P : Module.End Bit (Line I G)) (hp : ∀ x ∈ degree I G a, P x = x)
    (x : Line I G) (hx : x ∈ degree I G a) :
    P ((regularLineUnit U).symm (P x)) = (regularLineUnit U).symm x := by
  rw [hp x hx]
  exact hp _ (preserves (U⁻¹).val a x hx)

/-- Sandwich the inverse between two coefficient projections. -/
def restricted (U : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (P : Module.End Bit (Line I G)) :=
  P * (regularLineUnit U).symm.toLinearMap * P

/-- Theorem 3, algebraic action in the coset representation. Both branches
use the same low quotient and high ideal. The target and banks need not be zero. -/
theorem reversibleInverse (U : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (a k : ℕ) (L H : Module.End Bit (Line I G))
    (hl : ∀ x, x + L x ∈ degree I G a)
    (hh : ∀ x ∈ degree I G (a + 2 ^ k), H x = x)
    (x y : Line I G) (banks : Line I G × Line I G) :
    let M := regularLine U.val
    let lo := restricted U L
    let hi := restricted U H
    let result := (y + (regularLineUnit U).symm x, banks)
    (∀ j : ℕ, reduce I G U.val ^ (2 ^ j : ℕ) = 1 →
      lineAdder M M 1 lo hi (2 ^ (j + k)) x y banks = result) ∧
    (∀ B : Matrix I I Bit, reduce I G U.val * B = 1 →
      let P := regularLine (liftQuotient G B)
      lineAdder M (M * P) P lo hi (2 ^ k) x y banks = result) := by
  intro M lo hi result
  constructor
  · intro j h
    exact seedAdder (degree I G) (regularLineUnit U) lo hi a j k
      (seedResidual _ _ h) (lowSolve U a L hl) (highSolve U _ H hh) x y banks
  · intro B h
    exact liftedAdder (degree I G) (regularLineUnit U) (regularLine (liftQuotient G B))
      lo hi a k (liftedResidual _ _ h) (lowSolve U a L hl) (highSolve U _ H hh) x y banks

end
end QLDPCEncoding.DegreeCorrection
