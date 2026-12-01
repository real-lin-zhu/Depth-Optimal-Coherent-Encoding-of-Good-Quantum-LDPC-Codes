import QLDPCEncoding.LabelledFaces
import QLDPCEncoding.Factorization
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Line maps in local and physical coordinates

A local matrix acts independently at each address. A shifted endpoint
first pulls the line into its local view, where the same matrix applies.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

section Addresswise

variable {A B C G : Type*}

/-- Apply the same label map independently at every group address. -/
def atAddresses (T : Bits A →ₗ[Bit] Bits B) : Line A G →ₗ[Bit] Line B G where
  toFun x p := T (fun a => x (a, p.2)) p.1
  map_add' x y := by
    funext p
    exact congrFun (T.map_add (fun a => x (a, p.2)) (fun a => y (a, p.2))) p.1
  map_smul' r x := by
    funext p
    exact congrFun (T.map_smul r (fun a => x (a, p.2))) p.1

@[simp] theorem atAddresses_apply (T : Bits A →ₗ[Bit] Bits B)
    (x : Line A G) (b : B) (g : G) :
    atAddresses T x (b, g) = T (fun a => x (a, g)) b := rfl

theorem atAddresses_comp (S : Bits B →ₗ[Bit] Bits C) (T : Bits A →ₗ[Bit] Bits B) :
    atAddresses (G := G) (S.comp T) = (atAddresses S).comp (atAddresses T) := rfl

theorem atAddresses_injective (T : Bits A →ₗ[Bit] Bits B) (hT : Function.Injective T) :
    Function.Injective (atAddresses (G := G) T) := by
  intro x y h
  funext ⟨a, g⟩
  have hrow : T (fun a => x (a, g)) = T (fun a => y (a, g)) := by
    funext b
    exact congrFun h (b, g)
  exact congrFun (hT hrow) a

theorem range_atAddresses_eq_ker (U : Bits C →ₗ[Bit] Bits A)
    (T : Bits A →ₗ[Bit] Bits B) (h : LinearMap.range U = LinearMap.ker T) :
    LinearMap.range (atAddresses (G := G) U) = LinearMap.ker (atAddresses T) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext ⟨b, g⟩
    have hm : U (fun i => y (i, g)) ∈ LinearMap.ker T :=
      h ▸ LinearMap.mem_range_self U _
    exact congrFun (LinearMap.mem_ker.mp hm) b
  · intro hx
    have hr (g : G) : (fun a => x (a, g)) ∈ LinearMap.range U := by
      rw [h, LinearMap.mem_ker]
      funext b
      exact congrFun (LinearMap.mem_ker.mp hx) (b, g)
    choose pre hpre using hr
    refine ⟨fun p => pre p.2 p.1, ?_⟩
    funext ⟨a, g⟩
    exact congrFun (hpre g) a

variable [Fintype A] [Fintype B] [Fintype G]

theorem transpose_atAddresses (T : Bits A →ₗ[Bit] Bits B) :
    transpose (atAddresses (G := G) T) = atAddresses (transpose T) := by
  apply transpose_eq
  intro y x
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type, atAddresses_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simpa only [wordPairing_apply, dotProduct] using
    wordPairing_wordLinearMapTranspose T (fun b => y (b, g)) (fun a => x (a, g))

theorem transpose_mulVecLin (M : Matrix B A Bit) :
    transpose M.mulVecLin = M.transpose.mulVecLin := by
  apply transpose_eq
  intro y x
  simp only [wordPairing_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

end Addresswise

section Pullback

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem transpose_funCongrLeft (e : ι ≃ κ) :
    transpose (LinearEquiv.funCongrLeft Bit Bit e).toLinearMap =
      (LinearEquiv.funCongrLeft Bit Bit e.symm).toLinearMap := by
  apply transpose_eq
  intro y x
  change (∑ j : κ, y (e.symm j) * x j) = ∑ i : ι, y i * x (e i)
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun j => y (e.symm j) * x j)).symm

end Pullback

namespace PairedLabels

variable {A C G : Type*} [Group G]

/-- Orientation of one left line. -/
def leftOrientation (L : PairedLabels A G) : Bool → Equiv.Perm (A × G)
  | false => Equiv.refl _
  | true => L.leftView

/-- Orientation of one right line. -/
def rightOrientation (L : PairedLabels A G) : Bool → Equiv.Perm (A × G)
  | false => Equiv.refl _
  | true => L.rightView

@[simp] theorem leftOrientation_apply (L : PairedLabels A G) (h : Bool) (a : A) (g : G) :
    L.leftOrientation h (a, g) =
      (if h then L.inverse a else a, (if h then L.generator a else 1) * g) := by
  cases h <;> simp [leftOrientation, leftView]

@[simp] theorem rightOrientation_apply (L : PairedLabels A G) (h : Bool) (a : A) (g : G) :
    L.rightOrientation h (a, g) =
      (if h then L.inverse a else a, g * (if h then L.generator a else 1)) := by
  cases h <;> simp [rightOrientation, rightView]

@[simp] theorem leftOrientation_symm (L : PairedLabels A G) (h : Bool) :
    (L.leftOrientation h).symm = L.leftOrientation h := by
  apply Equiv.ext
  intro p
  cases h <;> rfl

@[simp] theorem rightOrientation_symm (L : PairedLabels A G) (h : Bool) :
    (L.rightOrientation h).symm = L.rightOrientation h := by
  apply Equiv.ext
  intro p
  cases h <;> rfl

variable [Fintype A]

theorem leftEndpoint_view (L : PairedLabels A G) (F : Matrix C A Bit) (h : Bool) :
    L.leftEndpoint F h = (atAddresses F.mulVecLin).comp
      (LinearEquiv.funCongrLeft Bit Bit (L.leftOrientation h)).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext ⟨c, g⟩
  cases h
  · rfl
  · rw [leftEndpoint_shifted_apply]
    change (∑ a, F c (L.inverse a) * x (a, (L.generator a)⁻¹ * g)) =
      ∑ a, F c a * x (L.inverse a, L.generator a * g)
    have hinv (a : A) : L.inverse (L.inverse a) = a := L.involutive a
    simpa only [hinv, L.generator_inverse, inv_inv] using
      (Equiv.sum_comp L.inverse (fun a => F c (L.inverse a) * x (a, (L.generator a)⁻¹ * g))).symm

theorem rightEndpoint_view (L : PairedLabels A G) (F : Matrix C A Bit) (h : Bool) :
    L.rightEndpoint F h = (atAddresses F.mulVecLin).comp
      (LinearEquiv.funCongrLeft Bit Bit (L.rightOrientation h)).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext ⟨c, g⟩
  cases h
  · rfl
  · rw [rightEndpoint_shifted_apply]
    change (∑ a, F c (L.inverse a) * x (a, g * (L.generator a)⁻¹)) =
      ∑ a, F c a * x (L.inverse a, g * L.generator a)
    have hinv (a : A) : L.inverse (L.inverse a) = a := L.involutive a
    simpa only [hinv, L.generator_inverse, inv_inv] using
      (Equiv.sum_comp L.inverse (fun a => F c (L.inverse a) * x (a, g * (L.generator a)⁻¹))).symm

end PairedLabels

end

end QLDPCEncoding
