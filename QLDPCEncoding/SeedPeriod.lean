import QLDPCEncoding.WeightedAugmentation
import QLDPCEncoding.EndpointRank
import Mathlib.GroupTheory.OrderOfElement

/-! Appendix B.1. A dimension subgroup cutoff bounds the augmentation
length. Select the deepest element outside the words already generated.
Every new generator doubles the number of available words. -/
namespace QLDPCEncoding.SeedPeriod
open scoped commutatorElement
noncomputable section
variable {G : Type} [Group G] [Fintype G] {n : ℕ}

def words (g : Fin n → G) : Submonoid G where
  carrier := {x | ∃ l : List (Fin n), (l.map g).prod = x}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨l ++ m, by simp⟩

private theorem double (g : Fin n → G) (x : G) (hx : x ∉ words g) :
    2 * Nat.card (words g) ≤ Nat.card (words (Fin.cons x g)) := by
  classical
  let S := words (Fin.cons x g)
  have incl : words g ≤ S := by
    rintro _ ⟨l,rfl⟩
    exact ⟨l.map Fin.succ, by simp [List.map_map, Function.comp_def]⟩
  have hX : x ∈ S := ⟨[0], by simp⟩
  have dis (a b : words g) : a.val ≠ x * b.val := by
    intro he
    have hi : b.val⁻¹ ∈ words g := by
      have h : b.val ^ (orderOf b.val - 1) = b.val⁻¹ := by
        apply mul_right_cancel (b := b.val)
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one, inv_mul_cancel]
      rw [← h]
      exact (words g).pow_mem b.property _
    apply hx
    simpa [he] using (words g).mul_mem a.property hi
  let f : Bool × words g → S := fun p =>
    if p.1 then ⟨x * p.2.val, S.mul_mem hX (incl p.2.property)⟩ else ⟨p.2.val, incl p.2.property⟩
  have hf : Function.Injective f := by
    rintro ⟨b,u⟩ ⟨c,v⟩ h
    have h' := congrArg Subtype.val h
    cases b <;> cases c <;> simp [f] at h' ⊢
    · exact h'
    · exact dis u v h'
    · exact dis v u h'.symm
    · exact h'
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by simp] using Nat.card_le_card_of_injective f hf

private def Complete (g : Fin n → G) (w : Fin n → ℕ) : Prop :=
  ∀ k x, x ∈ augmentationPowerSubgroup G k → x ∈ words g →
    ∃ l : List (Fin n), (l.map g).prod = x ∧ ∀ i ∈ l, k ≤ w i

private theorem select (s : ℕ) (hs : augmentationPowerSubgroup G s = ⊥)
    (fuel : ℕ) (n : ℕ) (g : Fin n → G) (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i ∧ w i < s ∧ g i ∈ augmentationPowerSubgroup G (w i))
    (hdeep : ∀ j a, a ∈ augmentationPowerSubgroup G j → a ∉ words g → ∀ i, j ≤ w i)
    (hc : Complete g w) (hn : 2 ^ n ≤ Nat.card (words g))
    (hf : Nat.log 2 (Fintype.card G) < n + fuel) :
    ∃ (m : ℕ) (f : Fin m → G) (v : Fin m → ℕ),
      m ≤ Nat.log 2 (Fintype.card G) ∧
      (∀ i, 0 < v i ∧ v i < s ∧ f i ∈ augmentationPowerSubgroup G (v i)) ∧
      ∀ k x, x ∈ augmentationPowerSubgroup G k →
        ∃ l : List (Fin m), (l.map f).prod = x ∧ ∀ i ∈ l, k ≤ v i := by
  classical
  have hbound : n ≤ Nat.log 2 (Fintype.card G) := by
    apply Nat.le_log_of_pow_le (by decide)
    exact hn.trans ((Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ words g))).trans_eq
      Nat.card_eq_fintype_card)
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases hall : ∀ x, x ∈ words g
    · exact ⟨n,g,w,hbound,hw, fun k x h => hc k x h (hall x)⟩
    push Not at hall
    obtain ⟨y,hy⟩ := hall
    have lt (k : ℕ) (x : G) (h : x ∈ augmentationPowerSubgroup G k) (hx : x ∉ words g) : k < s := by
      by_contra! hks
      have he : x ∈ augmentationPowerSubgroup G s := Ideal.pow_le_pow_right hks h
      rw [hs, Subgroup.mem_bot] at he
      exact hx (he.symm ▸ (words g).one_mem)
    let D := (Finset.range s).filter fun k => ∃ x, x ∈ augmentationPowerSubgroup G k ∧ x ∉ words g
    have hy1 : y ∈ augmentationPowerSubgroup G 1 := by
      change augmentationDifference y ∈ augmentationIdeal G ^ 1
      rw [Submodule.pow_one]; exact augmentationDifference_mem y
    have h1 : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt 1 y hy1 hy), y,hy1,hy⟩
    let k := D.max' ⟨1,h1⟩
    obtain ⟨x,hx,hout⟩ := (Finset.mem_filter.mp (D.max'_mem ⟨1,h1⟩)).2
    have hmax (j : ℕ) (a : G) (ha : a ∈ augmentationPowerSubgroup G j) (ho : a ∉ words g) :
        j ≤ k := Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt j a ha ho),a,ha,ho⟩)
    let g' : Fin (n+1) → G := Fin.cons x g
    let w' : Fin (n+1) → ℕ := Fin.cons k w
    have hn' : 2 ^ (n+1) ≤ Nat.card (words g') := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 hn).trans (double g x hout)
    have hw' : ∀ i, 0 < w' i ∧ w' i < s ∧ g' i ∈ augmentationPowerSubgroup G (w' i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨hmax 1 y hy1 hy, lt k x hx hout, hx⟩
      | succ i => simpa [w',g'] using hw i
    have hc' : Complete g' w' := by
      intro j a ha hgen
      by_cases hj : j ≤ k
      · obtain ⟨l,hl⟩ := hgen
        refine ⟨l,hl,fun i _ => ?_⟩
        cases i using Fin.cases with
        | zero => exact hj
        | succ i =>
          have hwi : k ≤ w i := hdeep k x hx hout i
          simpa [w'] using hj.trans hwi
      · have ho : a ∈ words g := by by_contra h; exact hj (hmax _ a ha h)
        obtain ⟨l,hl,hwL⟩ := hc _ _ ha ho
        refine ⟨l.map Fin.succ, by simpa [g',List.map_map,Function.comp_def] using hl, ?_⟩
        intro i hi
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
        simpa [w'] using hwL b hb
    have hd' : ∀ j a, a ∈ augmentationPowerSubgroup G j → a ∉ words g' → ∀ i, j ≤ w' i := by
      intro j a ha ho i
      have hold : a ∉ words g := by
        rintro ⟨l,rfl⟩
        exact ho ⟨l.map Fin.succ, by simp [g', List.map_map, Function.comp_def]⟩
      cases i using Fin.cases with
      | zero => exact hmax _ _ ha hold
      | succ i => simpa [w'] using hdeep j a ha hold i
    exact ih _ g' w' hw' hd' hc' hn' (by omega) (Nat.le_log_of_pow_le (by decide)
      (hn'.trans ((Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun a => a ∈ words g'))).trans_eq
        Nat.card_eq_fintype_card)))

theorem dimensionCutoff (hG : IsPGroup 2 G) (s : ℕ) (hs : augmentationPowerSubgroup G s = ⊥) :
    augmentationIdeal G ^ ((s-1) * Nat.log 2 (Fintype.card G) + 1) = ⊥ := by
  classical
  let g : Fin 0 → G := Fin.elim0
  let w : Fin 0 → ℕ := Fin.elim0
  have hc : Complete g w := by
    rintro k _ _ ⟨l,rfl⟩
    exact ⟨l,rfl, fun i => Fin.elim0 i⟩
  obtain ⟨m,f,v,hm,hv,hw⟩ := select s hs (Nat.log 2 (Fintype.card G) + 1) 0 g w
    (fun i => Fin.elim0 i) (fun _ _ _ _ i => Fin.elim0 i) hc
    (by rw [pow_zero]; exact Nat.card_pos) (by omega)
  have hsum : ∑ i, v i ≤ (s-1)*Nat.log 2 (Fintype.card G) := by
    calc
      _ ≤ ∑ _i : Fin m, (s-1) := Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hv i).2.1
      _ = (s-1)*m := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  apply eq_bot_iff.mpr
  refine (Ideal.pow_le_pow_right (Nat.add_le_add_right hsum 1)).trans ?_
  rw [augmentationIdeal_pow_eq_bot_of_weighted_generators hG f v
    (fun i => (hv i).1) (fun i => (hv i).2.2) ?_ ?_ ?_]
  · intro i
    apply hw
    change augmentationDifference (f i ^ 2) ∈ augmentationIdeal G ^ (2 * v i)
    rw [← augmentationDifference_square, pow_two, two_mul, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul (hv i).2.2 (hv i).2.2
  · intro i j
    apply hw
    let J := augmentationIdeal G ^ (v i + v j)
    have h₁ : augmentationDifference (f i) * augmentationDifference (f j) ∈ J := by
      unfold J
      rw [Ideal.IsTwoSided.pow_add]
      exact Ideal.mul_mem_mul (hv i).2.2 (hv j).2.2
    have h₂ : augmentationDifference (f j) * augmentationDifference (f i) ∈ J := by
      unfold J
      rw [add_comm, Ideal.IsTwoSided.pow_add]
      exact Ideal.mul_mem_mul (hv j).2.2 (hv i).2.2
    have h := J.sub_mem h₁ h₂
    rw [augmentationDifference_swap (f j) (f i), add_sub_cancel_left] at h
    have h' := J.mul_mem_right (MonoidAlgebra.of Bit G ((f j * f i)⁻¹)) h
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc (f j), mul_inv_cancel, map_one, mul_one] at h'
    exact h'
  · intro x
    have hx : x ∈ augmentationPowerSubgroup G 1 := by
      change augmentationDifference x ∈ augmentationIdeal G ^ 1
      rw [Submodule.pow_one]; exact augmentationDifference_mem x
    obtain ⟨l,hl,_⟩ := hw 1 x hx
    exact ⟨l,hl⟩

omit [Fintype G] in
/-- A faithful congruence representation with nilpotent augmentation image
forces the dimension subgroup at the truncation level to be trivial. -/
theorem cutoffOfRepresentation {R : Type} [Ring R] [Algebra Bit R]
    (φ : G →* R) (hf : Function.Injective φ) (J : Ideal R) [J.IsTwoSided]
    (s : ℕ) (hj : J ^ s = ⊥) (hφ : ∀ g, φ g - 1 ∈ J) :
    augmentationPowerSubgroup G s = ⊥ := by
  let M := MonoidAlgebra.lift Bit R G φ
  have hv (g : G) : M (augmentationDifference g) = φ g - 1 := by
    simp [M, augmentationDifference, MonoidAlgebra.of]
  have hw (l : List G) :
      M (augmentationWord id l) ∈ J ^ augmentationWordWeight (fun _ => 1) l := by
    induction l with
    | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | cons a l ih =>
      rw [augmentationWordWeight_cons, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      change M (augmentationDifference a * augmentationWord id l) ∈ _
      rw [map_mul, hv]
      exact Ideal.mul_mem_mul (hφ _) ih
  have hz : augmentationWordSpan (id : G → G) (fun _ => 1) s ≤ LinearMap.ker M.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    have h := (Ideal.pow_le_pow_right (I := J) hl) (hw l)
    rw [hj] at h
    exact h
  apply eq_bot_iff.mpr
  intro x hx
  have h := hz (augmentationIdeal_pow_mem_wordSpan id (fun _ => 1) (by simp)
    (fun g => ⟨[g],by simp⟩) s hx)
  change M (augmentationDifference x) = 0 at h
  rw [hv, sub_eq_zero] at h
  exact Subgroup.mem_bot.mpr (hf (h.trans (map_one φ).symm))

/-- Round (B.2) up to a dyadic exponent, simultaneously for all pivot sizes. -/
theorem dyadicPeriod (hG : IsPGroup 2 G) (s : ℕ) (hs : augmentationPowerSubgroup G s = ⊥) :
    ∃ j : ℕ, 2 ^ j ≤ 2 * ((s-1) * Nat.log 2 (Fintype.card G) + 1) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (U : Matrix I I (MonoidAlgebra Bit G)),
        U.map (augmentation (E := G)) = 1 → U ^ (2 ^ j : ℕ) = 1 := by
  let d := (s-1) * Nat.log 2 (Fintype.card G) + 1
  refine ⟨Nat.log 2 d + 1, ?_, ?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by unfold d; omega))
  · intro I _ _ U hu
    have hr : (U - 1).map (augmentation (E := G)) = 0 := by
      change (augmentation (E := G)).toRingHom.mapMatrix (U - 1) = 0
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr hu
    simpa only [add_sub_cancel] using dyadic_period_of_augmentationIdeal_power
      (U - 1) hr d _ (dimensionCutoff hG s hs) (Nat.lt_pow_succ_log_self (by decide) d).le

end
end QLDPCEncoding.SeedPeriod
