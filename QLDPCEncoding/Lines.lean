import QLDPCEncoding.Algebra
import QEC.Coding.Core.Definitions

/-!
# Shared-address face operators

Each direction acts independently on lines, with both directions sharing
the same address. This is the block product in Section 2.2.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A B C D E G : Type*}

abbrev Line (A G : Type*) := Bits (A × G)
abbrev Face (A B G : Type*) := A × B × G

def leftLine (L : Line A G →ₗ[Bit] Line C G) :
    Bits (Face A B G) →ₗ[Bit] Bits (Face C B G) where
  toFun x p := L (fun q => x (q.1, p.2.1, q.2)) (p.1, p.2.2)
  map_add' x y := by
    funext p
    exact congrFun (L.map_add (fun q => x (q.1, p.2.1, q.2))
      (fun q => y (q.1, p.2.1, q.2))) _
  map_smul' a x := by
    funext p
    exact congrFun (L.map_smul a (fun q => x (q.1, p.2.1, q.2))) _

def rightLine (R : Line B G →ₗ[Bit] Line D G) :
    Bits (Face A B G) →ₗ[Bit] Bits (Face A D G) where
  toFun x p := R (fun q => x (p.1, q.1, q.2)) (p.2.1, p.2.2)
  map_add' x y := by
    funext p
    exact congrFun (R.map_add (fun q => x (p.1, q.1, q.2))
      (fun q => y (p.1, q.1, q.2))) _
  map_smul' a x := by
    funext p
    exact congrFun (R.map_smul a (fun q => x (p.1, q.1, q.2))) _

@[simp] theorem leftLine_apply (L : Line A G →ₗ[Bit] Line C G)
    (x : Bits (Face A B G)) (c : C) (b : B) (g : G) :
    leftLine L x (c, b, g) = L (fun q => x (q.1, b, q.2)) (c, g) := rfl

@[simp] theorem rightLine_apply (R : Line B G →ₗ[Bit] Line D G)
    (x : Bits (Face A B G)) (a : A) (d : D) (g : G) :
    rightLine R x (a, d, g) = R (fun q => x (a, q.1, q.2)) (d, g) := rfl

theorem leftLine_comp (M : Line C G →ₗ[Bit] Line E G) (L : Line A G →ₗ[Bit] Line C G) :
    leftLine (B := B) (M.comp L) = (leftLine M).comp (leftLine L) := rfl

theorem rightLine_comp (M : Line D G →ₗ[Bit] Line E G) (R : Line B G →ₗ[Bit] Line D G) :
    rightLine (A := A) (M.comp R) = (rightLine M).comp (rightLine R) := rfl

@[simp] theorem leftLine_id :
    leftLine (B := B) (LinearMap.id : Module.End Bit (Line A G)) = LinearMap.id := rfl

@[simp] theorem rightLine_id :
    rightLine (A := A) (LinearMap.id : Module.End Bit (Line B G)) = LinearMap.id := rfl

def leftEquiv (L : Line A G ≃ₗ[Bit] Line C G) :
    Bits (Face A B G) ≃ₗ[Bit] Bits (Face C B G) :=
  LinearEquiv.ofLinearMap (leftLine L.toLinearMap) (leftLine L.symm.toLinearMap)
    (by rw [← leftLine_comp, LinearEquiv.comp_symm, leftLine_id])
    (by rw [← leftLine_comp, LinearEquiv.symm_comp, leftLine_id])

def rightEquiv (R : Line B G ≃ₗ[Bit] Line D G) :
    Bits (Face A B G) ≃ₗ[Bit] Bits (Face A D G) :=
  LinearEquiv.ofLinearMap (rightLine R.toLinearMap) (rightLine R.symm.toLinearMap)
    (by rw [← rightLine_comp, LinearEquiv.comp_symm, rightLine_id])
    (by rw [← rightLine_comp, LinearEquiv.symm_comp, rightLine_id])

/-- A rectangular line operator with a binary endomorphism of the address
space at each matrix entry. -/
def blockLine [Fintype A] (L : C → A → Module.End Bit (Bits G)) :
    Line A G →ₗ[Bit] Line C G where
  toFun x p := ∑ a, L p.1 a (fun g => x (a, g)) p.2
  map_add' x y := by
    funext p
    change (∑ a, L p.1 a ((fun g => x (a, g)) + (fun g => y (a, g))) p.2) = _
    simp [Finset.sum_add_distrib]
  map_smul' k x := by
    funext p
    change (∑ a, L p.1 a (k • (fun g => x (a, g))) p.2) = _
    simp [Finset.mul_sum]

theorem blockLine_left_right_commute [Fintype A] [Fintype B]
    (L : C → A → Module.End Bit (Bits G)) (R : D → B → Module.End Bit (Bits G))
    (hc : ∀ c a d b, Commute (L c a) (R d b)) :
    (leftLine (blockLine L)).comp (rightLine (blockLine R)) =
      (rightLine (blockLine R)).comp (leftLine (blockLine L)) := by
  apply LinearMap.ext
  intro x
  funext ⟨c, d, g⟩
  change
    (∑ a, L c a (fun h => ∑ b, R d b (fun i => x (a, b, i)) h) g) =
      ∑ b, R d b (fun h => ∑ a, L c a (fun i => x (a, b, i)) h) g
  have hL (a : A) :
      (fun h => ∑ b, R d b (fun i => x (a, b, i)) h) =
        ∑ b, R d b (fun i => x (a, b, i)) := by
    funext h
    simp only [Finset.sum_apply]
  have hR (b : B) :
      (fun h => ∑ a, L c a (fun i => x (a, b, i)) h) =
        ∑ a, L c a (fun i => x (a, b, i)) := by
    funext h
    simp only [Finset.sum_apply]
  simp_rw [hL, hR, map_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun M : Module.End Bit (Bits G) => M (fun h => x (a, b, h)) g) (hc c a d b).eq

/-- Left and right translations of an address commute, also for repeated
labels in the generating list. -/
def leftShift [Group G] (s : G) : Module.End Bit (Bits G) where
  toFun x g := x (s⁻¹ * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightShift [Group G] (s : G) : Module.End Bit (Bits G) where
  toFun x g := x (g * s⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leftShift_commute_rightShift [Group G] (s t : G) :
    Commute (leftShift s) (rightShift t) := by
  apply LinearMap.ext
  intro x
  funext g
  exact congrArg x (mul_assoc s⁻¹ g t⁻¹)

end

end QLDPCEncoding
