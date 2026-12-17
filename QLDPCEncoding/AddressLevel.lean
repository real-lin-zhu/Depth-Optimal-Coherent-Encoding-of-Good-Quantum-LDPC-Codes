import QLDPCEncoding.AddressExtension
import QLDPCEncoding.WalkAmplification
import Mathlib.Algebra.BigOperators.Fin

namespace QLDPCEncoding

/-- An ordered group representation with named generators. -/
structure AddressLevel (I : Type) where
  X : Type
  eqX : DecidableEq X
  n : ℕ
  order : Fin n ≃ X
  ops : AddressOps X
  label : I → X

namespace AddressLevel
open AddressOps.Edge
attribute [local instance] eqX
variable {I H A C : Type} [Group H] {a c : ℕ} (B : AddressLevel I)

def Represents (s : I → H) : Prop :=
  ∃ e : B.X ≃ H, B.ops.Models e ∧ ∀ i, e (B.label i) = s i

theorem size [Fintype H] {s : I → H} (h : B.Represents s) :
    B.n = Fintype.card H := by
  obtain ⟨e,_⟩ := h
  exact (Fintype.card_fin B.n).symm.trans (Fintype.card_congr (B.order.trans e))

def power : (k : ℕ) → WalkPowerLabel I k → B.X
  | 0 => B.label
  | k+1 => fun p => B.ops.mul (power k p.1) (power k p.2)

def paired (k m : ℕ) : AddressLevel (Bool × Fin (m+1) × WalkPowerLabel I k) where
  X := B.X
  eqX := B.eqX
  n := B.n
  order := B.order
  ops := B.ops
  label p := if p.1 then B.ops.inv (B.power k p.2.2) else B.power k p.2.2

theorem paired_spec {s : I → H} (h : B.Represents s) (k m : ℕ) :
    (B.paired k m).Represents (pairedPowerLabels s k m).generator := by
  obtain ⟨e,ho,hv⟩ := h
  have hp (j : ℕ) (p : WalkPowerLabel I j) :
      e (B.power j p) = powerWalkGenerator s j p := by
    induction j with
    | zero => exact hv _
    | succ j ih =>
      rw [power,powerWalkGenerator,ho.mul,ih,ih]
  refine ⟨e,ho,?_⟩
  rintro ⟨b,i,p⟩
  cases b
  · exact hp k p
  · exact (ho.inv _).trans (congrArg Inv.inv (hp k p))

def edgeIndices (u : Fin a ≃ I) : Fin (a*B.n) ≃ I × B.X :=
  finProdFinEquiv.symm.trans (u.prodCongr B.order)

def checkIndices (w : Fin c ≃ C) : Fin (2*(c*B.n)) ≃ Bool × C × B.X :=
  finProdFinEquiv.symm.trans
    (finTwoEquiv.prodCongr (finProdFinEquiv.symm.trans (w.prodCongr B.order)))

def extend (u : Fin a ≃ I) (w : Fin c ≃ C) (P : Matrix C I Bit) :
    AddressLevel (Bool × Bool × I) :=
  let edges := B.edgeIndices u
  let checks := B.checkIndices w
  let T := basis B.ops edges checks B.label P
  { X := Pair T B.X
    eqX := inferInstanceAs (DecidableEq (Bits (Fin T.size) × B.X))
    n := 2^T.size*B.n
    order := finProdFinEquiv.symm.trans
      (finFunctionFinEquiv.symm.prodCongr B.order)
    ops := liftOps B.ops edges T
    label := liftedLabel B.ops edges B.label T }

theorem extend_spec [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {s : I → H} (h : B.Represents s)
    (u : Fin a ≃ I) (w : Fin c ≃ C) (P : Matrix C I Bit) :
    (B.extend u w P).Represents (cayleyExtensionLazyGenerator s (Matrix.toLin' P)) := by
  obtain ⟨e,ho,hv⟩ := h
  exact lift_models B.ops (B.edgeIndices u) (B.checkIndices w) B.label P e s ho hv

end AddressLevel
end QLDPCEncoding
