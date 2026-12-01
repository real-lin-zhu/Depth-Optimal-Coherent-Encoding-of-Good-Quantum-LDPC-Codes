import QLDPCEncoding.PairedRankProbability
import QLDPCEncoding.TannerProductExpansion
import QEC.Coding.CSS.ParityChecks

/-!
# Joint local-code selection

A finite union bound combines the two literal augmented rank tests
with an event on both local matrices. This applies to the manuscript's
simultaneous primal and dual product-expansion event.
-/

namespace QLDPCEncoding

noncomputable section

open QEC.Coding

/-- The fraction of samples satisfying an event in a finite uniform
experiment. -/
def finiteUniformMass (Ω : Type*) (event : Ω → Prop) : ℝ :=
  (Nat.card {x : Ω // event x} : ℝ) / Nat.card Ω

/-- Inclusion of finite events gives the corresponding mass inequality. -/
theorem finiteUniformMass_mono {Ω : Type*} [Finite Ω] {p q : Ω → Prop}
    (h : ∀ x, p x → q x) : finiteUniformMass Ω p ≤ finiteUniformMass Ω q := by
  unfold finiteUniformMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun x : {x : Ω // p x} => (⟨x.1, h x.1 x.2⟩ : {x : Ω // q x}))
    (fun _ _ hxy => Subtype.ext (congrArg (fun y : {x : Ω // q x} => y.1) hxy))

/-- Reindexing all samples by an equivalence preserves uniform mass. -/
theorem finiteUniformMass_equiv {Ω Ξ : Type*} (e : Ω ≃ Ξ) (p : Ξ → Prop) :
    finiteUniformMass Ω (fun x => p (e x)) = finiteUniformMass Ξ p := by
  unfold finiteUniformMass
  rw [Nat.card_congr (e.subtypeEquiv (p := fun x => p (e x)) (q := p) (fun _ => Iff.rfl)), Nat.card_congr e]

/-- A finite union has mass at most the sum of the individual masses. -/
theorem finiteUniformMass_exists_le_sum {Ω I : Type*} [Finite Ω] [Fintype I] (p : I → Ω → Prop) :
    finiteUniformMass Ω (fun x => ∃ i, p i x) ≤ ∑ i, finiteUniformMass Ω (p i) := by
  classical
  let f (x : {x : Ω // ∃ i, p i x}) : Σ i : I, {x : Ω // p i x} :=
    ⟨Classical.choose x.2, ⟨x.1, Classical.choose_spec x.2⟩⟩
  have hcard := Nat.card_le_card_of_injective f
    (fun _ _ hxy => Subtype.ext (congrArg (fun z => z.2.1) hxy))
  rw [Nat.card_sigma] at hcard
  unfold finiteUniformMass
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcard

/-- The two-event bound also applies when the events overlap. -/
theorem finiteUniformMass_or_le {Ω : Type*} [Finite Ω] (p q : Ω → Prop) :
    finiteUniformMass Ω (fun x => p x ∨ q x) ≤ finiteUniformMass Ω p + finiteUniformMass Ω q := by
  classical
  let f (x : {x : Ω // p x ∨ q x}) : {x : Ω // p x} ⊕ {x : Ω // q x} :=
    if hx : p x then .inl ⟨x.1, hx⟩ else .inr ⟨x.1, x.2.resolve_left hx⟩
  let g : {x : Ω // p x} ⊕ {x : Ω // q x} → Ω := Sum.elim Subtype.val Subtype.val
  have hg (x : {x : Ω // p x ∨ q x}) : g (f x) = x.1 := by
    by_cases hx : p x <;> simp [f, g, hx]
  have hcard := Nat.card_le_card_of_injective f (fun x y h => Subtype.ext ((hg x).symm.trans ((congrArg g h).trans (hg y))))
  rw [Nat.card_sum] at hcard
  unfold finiteUniformMass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcard

/-- A natural-number counting bound gives a bound on the uniform mass. -/
theorem finiteUniformMass_le_div_of_card_mul_le {Ω : Type*} [Finite Ω] [Nonempty Ω] {p : Ω → Prop}
    {scale bound : ℕ} (hs : 0 < scale) (h : Nat.card {x : Ω // p x} * scale ≤ bound * Nat.card Ω) :
    finiteUniformMass Ω p ≤ (bound : ℝ) / scale := by
  unfold finiteUniformMass
  have hp : 0 < (Nat.card Ω : ℝ) := by exact_mod_cast Nat.card_pos
  apply (div_le_div_iff₀ hp (by exact_mod_cast hs)).mpr
  exact_mod_cast h

private theorem exists_of_three_failure_masses_lt_one {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (A B C : Ω → Prop)
    (h : finiteUniformMass Ω A + finiteUniformMass Ω B + finiteUniformMass Ω C < 1) :
    ∃ x, ¬ A x ∧ ¬ B x ∧ ¬ C x := by
  classical
  by_contra hn
  have hfallback (x : Ω) (ha : ¬ A x) (hb : ¬ B x) : C x := by
    by_contra hc
    exact hn ⟨x, ha, hb, hc⟩
  let f (x : Ω) : {x // A x} ⊕ ({x // B x} ⊕ {x // C x}) :=
    if ha : A x then .inl ⟨x, ha⟩
    else if hb : B x then .inr (.inl ⟨x, hb⟩)
    else .inr (.inr ⟨x, hfallback x ha hb⟩)
  let g : {x // A x} ⊕ ({x // B x} ⊕ {x // C x}) → Ω :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have hleft : Function.LeftInverse g f := by
    intro x
    by_cases ha : A x <;> by_cases hb : B x <;> simp [f, g, ha, hb]
  have hcard := Nat.card_le_card_of_injective f hleft.injective
  rw [Nat.card_sum, Nat.card_sum] at hcard
  have hc : (Nat.card Ω : ℝ) ≤
      (Nat.card {x // A x} : ℝ) + Nat.card {x // B x} + Nat.card {x // C x} := by
    exact_mod_cast (hcard.trans_eq (Nat.add_assoc _ _ _).symm)
  have hpos : 0 < (Nat.card Ω : ℝ) := by exact_mod_cast Nat.card_pos
  unfold finiteUniformMass at h
  rw [← add_div, ← add_div] at h
  have := (div_lt_iff₀ hpos).mp h
  linarith only [this, hc]

theorem finiteUniformMass_fst {U V : Type*} [Finite V] [Nonempty V] (A : U → Prop) :
    finiteUniformMass (U × V) (fun p => A p.1) = finiteUniformMass U A := by
  unfold finiteUniformMass
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (β := V) (p := A)), Nat.card_prod, Nat.card_prod]
  push_cast
  have h : (Nat.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact mul_div_mul_right _ _ h

theorem finiteUniformMass_snd {U V : Type*} [Finite U] [Nonempty U] (A : V → Prop) :
    finiteUniformMass (U × V) (fun p => A p.2) = finiteUniformMass V A := by
  let f := (Equiv.prodComm U V).subtypeEquiv (p := fun p : U × V => A p.2) (q := fun p : V × U => A p.1)
    (fun p => by simp)
  calc
    _ = finiteUniformMass (V × U) (fun p => A p.1) := by
      unfold finiteUniformMass
      rw [Nat.card_congr f, Nat.card_congr (Equiv.prodComm U V)]
    _ = _ := finiteUniformMass_fst A

variable {C B G : Type} [Fintype C] [Fintype B] [Group G]

/-- The rank contribution is at most `2^(-k)` when there are at
least `k` more inverse pairs than rows. -/
theorem paired_rank_fraction_le_of_gap (k : ℕ) (h : Fintype.card C + k ≤ Fintype.card B) :
    ((2 ^ Fintype.card C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card B ≤ 1 / (2 : ℝ) ^ k := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hr : ((2 ^ Fintype.card C - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card C := by
    exact_mod_cast Nat.sub_le ((2 : ℕ) ^ Fintype.card C) 1
  calc
    _ ≤ (2 : ℝ) ^ Fintype.card C * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (2 : ℝ) ^ (Fintype.card C + k) := (pow_add _ _ _).symm
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) h

/-- The two stacked ranks can be required together with any event
whose joint failure mass leaves room for the two rank failures. -/
theorem exists_pairedLocalMatrices (L R : PairedLabels (Bool × B) G)
    (hL : ∀ p, L.inverse p = (!p.1, p.2)) (hR : ∀ p, R.inverse p = (!p.1, p.2))
    (Good : Matrix C (Bool × B) Bit × Matrix C (Bool × B) Bit → Prop)
    (h : finiteUniformMass (Matrix C (Bool × B) Bit × Matrix C (Bool × B) Bit) (fun p => ¬ Good p) +
      2 * (((2 ^ Fintype.card C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card B) < 1) :
    ∃ H J : Matrix C (Bool × B) Bit,
      Function.Surjective (augmentedEndpointStack L H).mulVec ∧
      Function.Surjective (augmentedEndpointStack R J).mulVec ∧ Good (H, J) := by
  let M := Matrix C (Bool × B) Bit
  let badL (H : M) := ¬ Function.Surjective (augmentedEndpointStack L H).mulVec
  let badR (J : M) := ¬ Function.Surjective (augmentedEndpointStack R J).mulVec
  let T := ((2 ^ Fintype.card C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card B
  have hl : finiteUniformMass (M × M) (fun p => badL p.1) ≤ T :=
    (finiteUniformMass_fst (V := M) badL).le.trans (pairedEndpointStack_failure_bound (C := C) L hL)
  have hr : finiteUniformMass (M × M) (fun p => badR p.2) ≤ T :=
    (finiteUniformMass_snd (U := M) badR).le.trans (pairedEndpointStack_failure_bound (C := C) R hR)
  change finiteUniformMass (M × M) (fun p => ¬ Good p) + 2 * T < 1 at h
  have hmass : finiteUniformMass (M × M) (fun p => badL p.1) +
      finiteUniformMass (M × M) (fun p => badR p.2) +
      finiteUniformMass (M × M) (fun p => ¬ Good p) < 1 := by
    linarith only [hl, hr, h]
  obtain ⟨⟨H, J⟩, hH, hJ, hG⟩ :=
    exists_of_three_failure_masses_lt_one (fun p : M × M => badL p.1)
      (fun p => badR p.2) (fun p => ¬ Good p) hmass
  exact ⟨H, J, not_not.mp hH, not_not.mp hJ, not_not.mp hG⟩

/-- The product-expansion event for the actual local row and kernel
codes in the two physical sectors. -/
def NativeProductExpansionEvent (ρ : ℝ)
    (p : Matrix C (Bool × B) Bit × Matrix C (Bool × B) Bit) : Prop :=
  Tanner.HasProductExpansion (parityCheckRowCode p.1.mulVecLin) (parityCheckKernelCode p.2.mulVecLin)
      (ρ * Fintype.card (Bool × B)) ∧
    Tanner.HasProductExpansion (parityCheckKernelCode p.1.mulVecLin) (parityCheckRowCode p.2.mulVecLin)
      (ρ * Fintype.card (Bool × B))

/-- A sufficiently probable product-expansion event yields the
simultaneous local data for the native encoder and distance proofs. -/
theorem exists_paired_nativeLocalData (L R : PairedLabels (Bool × B) G)
    (hL : ∀ p, L.inverse p = (!p.1, p.2)) (hR : ∀ p, R.inverse p = (!p.1, p.2)) (ρ : ℝ)
    (hgap : Fintype.card C + 3 ≤ Fintype.card B)
    (hExpansion : finiteUniformMass (Matrix C (Bool × B) Bit × Matrix C (Bool × B) Bit)
      (fun p => ¬ NativeProductExpansionEvent ρ p) ≤ 1 / 2) :
    ∃ H J : Matrix C (Bool × B) Bit,
      Function.Surjective (augmentedEndpointStack L H).mulVec ∧
      Function.Surjective (augmentedEndpointStack R J).mulVec ∧ NativeProductExpansionEvent ρ (H, J) := by
  apply exists_pairedLocalMatrices L R hL hR (NativeProductExpansionEvent ρ)
  have hRank := paired_rank_fraction_le_of_gap (C := C) (B := B) 3 hgap
  rw [show (1 : ℝ) / 2 ^ (3 : ℕ) = 1 / 8 by norm_num] at hRank
  linarith only [hRank, hExpansion]

end

end QLDPCEncoding
