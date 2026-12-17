import QLDPCEncoding.ExtensionTower

namespace QLDPCEncoding.FreeSeed
open ExpandingTowerLevel
noncomputable section

/-- The finite permutation representation consequence of property (T)
used from Ershov, Jaikin-Zapirain and Kassabov, Theorem 1.1. -/
def FiniteActionGap (K : Type) [Group K] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (v : I → K) (κ : ℝ),
    0 < κ ∧ κ ≤ 1 ∧
    ∀ (X : Type) [Fintype X] (a : X → K → X), (∀ x, a x 1 = x) →
      (∀ x g h, a (a x g) h = a x (g*h)) →
      (∀ x y, ∃ g, a x g = y) →
      ∀ f : X → ℝ, (∑ x, f x) = 0 → ∃ i,
        κ^2 * sumSquares f ≤ sumSquares (fun x => f (a x (v i)) - f x)

def evaluation : EL →* (RingAt 1)ˣ := (Units.map (proj 1).toMonoidHom).comp EL.subtype
abbrev Cosets := evaluation.range
instance : Fintype Cosets := Fintype.ofFinite _

def repCoset (b : Cosets) : EL := Classical.choose b.property
theorem repCoset_spec (b : Cosets) : evaluation (repCoset b) = b.val := Classical.choose_spec b.property

def shift (b : Cosets) (g : EL) : Cosets := b * evaluation.rangeRestrict g

def schreier (b : Cosets) (g : EL) : Γ :=
  let u := repCoset b*g*(repCoset (shift b g))⁻¹
  ⟨u.val,u.property,by
    change evaluation (repCoset b*g*(repCoset (shift b g))⁻¹) = 1
    rw [map_mul,map_mul,map_inv,repCoset_spec,repCoset_spec]
    exact mul_inv_cancel _⟩

theorem shift_mul (b : Cosets) (g h : EL) : shift (shift b g) h = shift b (g*h) := by
  simp [shift,mul_assoc]

theorem schreier_mul (b : Cosets) (g h : EL) :
    schreier b (g*h) = schreier b g * schreier (shift b g) h := by
  apply Subtype.ext
  simp only [schreier,shift_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  group

def action (s : ℕ) (p : Cosets × seed s) (g : EL) : Cosets × seed s :=
  (shift p.1 g,p.2*project s (schreier p.1 g))

theorem action_one (s : ℕ) (p : Cosets × seed s) : action s p 1 = p := by
  have hu : schreier p.1 1 = 1 := by
    apply Subtype.ext
    simp [schreier,shift]
  simp [action,hu,shift]

theorem action_mul (s : ℕ) (p : Cosets × seed s) (g h : EL) :
    action s (action s p g) h = action s p (g*h) := by
  simp [action,shift_mul,schreier_mul,mul_assoc]

theorem transitive (s : ℕ) (x y : Cosets × seed s) :
    ∃ g : EL, action s x g = y := by
  obtain ⟨a,ha,he⟩ := (x.2⁻¹*y.2).property
  let u : EL := ⟨a,ha.1⟩
  let g := (repCoset x.1)⁻¹ * u * repCoset y.1
  have hu : evaluation u = 1 := ha.2
  have hb : shift x.1 g = y.1 := by
    apply Subtype.ext
    change x.1.val * evaluation g = y.1.val
    unfold g
    rw [map_mul,map_mul,map_inv,repCoset_spec,repCoset_spec,hu]
    group
  have hc : schreier x.1 g = (⟨a,ha⟩ : Γ) := by
    apply Subtype.ext
    change (repCoset x.1 * g * (repCoset (shift x.1 g))⁻¹).val = a
    rw [hb]
    unfold g
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
  have hp : project s ⟨a,ha⟩ = x.2⁻¹*y.2 := Subtype.ext he
  exact ⟨g,Prod.ext hb (by change x.2 * project s (schreier x.1 g) = y.2; rw [hc,hp,mul_inv_cancel_left])⟩

/-- Choose the coset representatives once, before the truncation parameter.
All quotient walks use the same symmetric list. -/
theorem transferGap (h : FiniteActionGap EL) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Γ) (inv : Equiv.Perm I) (κ : ℝ),
      (∀ i, u (inv i) = (u i)⁻¹) ∧ 0 < κ ∧ κ ≤ 1 ∧ Displacement u κ := by
  obtain ⟨I,_,_,v,κ,hk,h1,h⟩ := h
  let u : Bool × Cosets × I → Γ := fun p =>
    if p.1 then (schreier p.2.1 (v p.2.2))⁻¹ else schreier p.2.1 (v p.2.2)
  let inv := Equiv.boolNot.prodCongr (Equiv.refl (Cosets × I))
  refine ⟨_,inferInstance,inferInstance,u,inv,κ,?_,hk,h1,?_⟩
  · rintro ⟨b,c,i⟩
    cases b <;> simp [u,inv]
  intro t f hf
  let F : Cosets × seed (t+2) → ℝ := fun p => f p.2
  have hz : (∑ p, F p) = 0 := by simp [F,Fintype.sum_prod_type,hf]
  obtain ⟨i,hi⟩ := h _ (action (t+2)) (action_one _) (action_mul _) (transitive _) F hz
  by_contra! hn
  have hlt : sumSquares (fun x => F (action (t+2) x (v i)) - F x) <
      κ^2*sumSquares F := by
    unfold sumSquares
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro b _
    exact hn (false,b,i)
  exact hi.not_gt hlt

attribute [local instance] ExpandingTowerLevel.labels ExpandingTowerLevel.group ExpandingTowerLevel.finite

theorem mainFamily (h : FiniteActionGap EL) (k : ℕ) (R : ℝ) (hR : 0 < R) (hR' : R < 1) :
    ∃ Y : ExpandingTowerLevel,
      (∀ t, 2 ^ (t+2) - 2 ≤ Nat.log 2 (Fintype.card (Y.H t))) ∧
      HasNativeCodeFamily Y.H Y.generator R k := by
  obtain ⟨I,_,_,u,inv,κ,hi,hk,h1,hd⟩ := transferGap h
  obtain ⟨Y,_,hg,hfam⟩ := freeFamily u inv hi hk h1 hd k R hR hR'
  exact ⟨Y,hg,hfam⟩

end
end QLDPCEncoding.FreeSeed
