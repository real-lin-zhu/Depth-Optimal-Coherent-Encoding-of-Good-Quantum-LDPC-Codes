import QLDPCEncoding.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Sparse CNOT layers

An edge stores its target first and its control second. A matching is a
parallel CNOT layer between two physically disjoint registers. Its linear
contribution is the XOR of the addressed control bits.
-/

namespace QLDPCEncoding

variable {I J : Type*}

structure Matching (I J : Type*) where
  edges : Finset (J × I)
  targets : Set.InjOn Prod.fst (↑edges : Set (J × I))
  controls : Set.InjOn Prod.snd (↑edges : Set (J × I))

namespace Matching

/-- A translation or any other bijective routing is one matching. -/
def ofEquiv [Fintype I] (e : I ≃ J) : Matching I J where
  edges := Finset.univ.map
    ⟨fun i => (e i, i), fun _ _ h => congrArg Prod.snd h⟩
  targets := by
    intro a ha b hb h
    rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, _, rfl⟩
    exact congrArg (fun i => (e i, i)) (e.injective h)
  controls := by
    intro a ha b hb h
    rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, _, rfl⟩
    exact congrArg (fun i => (e i, i)) h

@[simp] theorem card_ofEquiv [Fintype I] (e : I ≃ J) :
    (ofEquiv e).edges.card = Fintype.card I := by
  simp [ofEquiv]

def linear [DecidableEq J] (m : Matching I J) : Bits I →ₗ[Bit] Bits J where
  toFun x j := ∑ e ∈ m.edges, if e.1 = j then x e.2 else 0
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp
  map_smul' k x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp

@[simp] theorem linear_apply [DecidableEq J] (m : Matching I J) (x : Bits I) (j : J) :
    m.linear x j = ∑ e ∈ m.edges, if e.1 = j then x e.2 else 0 := rfl

theorem linear_ofEquiv [Fintype I] [DecidableEq J] (e : I ≃ J) (x : Bits I) :
    (ofEquiv e).linear x = x ∘ e.symm := by
  classical
  funext j
  rw [linear_apply, ofEquiv, Finset.sum_map]
  change (∑ i : I, if e i = j then x i else 0) = x (e.symm j)
  simp_rw [← e.eq_symm_apply]
  simp

end Matching

abbrev SparseLayers (I J : Type*) := List (Matching I J)

namespace SparseLayers

/-- All layers in a shear have the same unchanged source register. -/
def linear [DecidableEq J] : SparseLayers I J → (Bits I →ₗ[Bit] Bits J)
  | [] => 0
  | m :: ms => m.linear + linear ms

def gateCount (layers : SparseLayers I J) : ℕ := (layers.map (·.edges.card)).sum

end SparseLayers

end QLDPCEncoding
