import QLDPCEncoding.SchreierGap

namespace QLDPCEncoding.FreeSeed
open ExpandingTowerLevel
noncomputable section

/-- The finite-dimensional real Kazhdan pair inequality in coordinates.
The vector is perpendicular to every invariant vector of the representation. -/
def OrthogonalGap (K : Type) [Group K] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (v : I → K) (κ : ℝ),
    0 < κ ∧ κ ≤ 1 ∧
    ∀ (X : Type) [Fintype X] (ρ : K →* Module.End ℝ (X → ℝ)),
      (∀ g f, sumSquares (ρ g f) = sumSquares f) →
      ∀ f : X → ℝ, (∀ u : X → ℝ, (∀ g, ρ g u = u) → (∑ x, f x * u x) = 0) →
        ∃ i, κ^2 * sumSquares f ≤ sumSquares (ρ (v i) f - f)

theorem permutationGap {K : Type} [Group K] (h : OrthogonalGap K) :
    FiniteActionGap K := by
  obtain ⟨I,_,_,v,κ,hκ,h1,hρ⟩ := h
  refine ⟨I,‹Fintype I›,‹Nonempty I›,v,κ,hκ,h1,?_⟩
  intro X _ a ha hm ht f hf
  let ρ : K →* Module.End ℝ (X → ℝ) :=
    { toFun := fun g =>
        { toFun := fun u x => u (a x g)
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_one' := by
        apply LinearMap.ext
        intro u
        funext x
        exact congrArg u (ha x)
      map_mul' := by
        intro g k
        apply LinearMap.ext
        intro u
        funext x
        exact congrArg u (hm x g k).symm }
  have ho (g : K) (u : X → ℝ) : sumSquares (ρ g u) = sumSquares u := by
    let e : X ≃ X := ⟨fun x => a x g,fun x => a x g⁻¹,
      fun x => by simp only [hm,mul_inv_cancel,ha],fun x => by simp only [hm,inv_mul_cancel,ha]⟩
    exact e.sum_comp (fun x => u x ^ 2)
  apply hρ X ρ ho f
  intro u hu
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    obtain ⟨x⟩ := h
    have hc (y : X) : u y = u x := by
      obtain ⟨g,hg⟩ := ht x y
      rw [← hg]
      exact congrFun (hu g) x
    calc
      _ = ∑ y, f y * u x := Finset.sum_congr rfl fun y _ => congrArg (f y * ·) (hc y)
      _ = 0 := by rw [← Finset.sum_mul,hf,zero_mul]

attribute [local instance] ExpandingTowerLevel.labels ExpandingTowerLevel.group ExpandingTowerLevel.finite

theorem familyOfKazhdanPair (h : OrthogonalGap EL) (k : ℕ) (R : ℝ) (hR : 0 < R) (hR' : R < 1) :
    ∃ Y : ExpandingTowerLevel,
      (∀ t, 2 ^ (t+2) - 2 ≤ Nat.log 2 (Fintype.card (Y.H t))) ∧
      HasNativeCodeFamily Y.H Y.generator R k :=
  mainFamily (permutationGap h) k R hR hR'

end
end QLDPCEncoding.FreeSeed
