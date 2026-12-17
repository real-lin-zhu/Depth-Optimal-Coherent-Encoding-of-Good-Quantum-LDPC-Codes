import QLDPCEncoding.NativeCodeFamily
import QLDPCEncoding.SeedGap

namespace QLDPCEncoding
noncomputable section

/-- Fixed labels and a common gap, indexed only by the seed truncation. -/
structure ExpandingTowerLevel where
  I : Type
  [labels : Fintype I]
  [inh : Nonempty I]
  H : ℕ → Type
  [group : ∀ t, Group (H t)]
  [finite : ∀ t, Fintype (H t)]
  generator : ∀ t, I → H t
  inv : Equiv.Perm I
  symmetric : ∀ t i, generator t (inv i) = (generator t i)⁻¹
  two : ∀ t, IsPGroup 2 (H t)
  gap : ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧
    ∀ t, WalkNormBound (fun i => Equiv.mulRight (generator t i)) lam

namespace ExpandingTowerLevel
attribute [local instance] labels inh group finite

def Step (X Y : ExpandingTowerLevel) : Prop :=
  ∃ C : ℕ, ∀ t, ∃ K : Subgroup (Y.H t), (∀ e : K, e ^ 2 = 1) ∧
    ∃ _h : K.Normal, Nonempty ((Y.H t ⧸ K) ≃* X.H t) ∧
    Fintype.card (X.H t) ≤ Fintype.card (Y.H t) ∧
    Fintype.card (X.H t) ≤ Nat.log 2 (Fintype.card (Y.H t)) ∧
    Nat.log 2 (Fintype.card (Y.H t)) ≤ C * Fintype.card (X.H t)

set_option maxHeartbeats 1200000 in
theorem nextLevel (X : ExpandingTowerLevel) {k : ℕ}
    (gen : AddressLevel.Generated (H := X.H) X.generator k) :
    ∃ Y, Step X Y ∧ AddressLevel.Generated (H := Y.H) Y.generator (k+1) := by
  obtain ⟨lam,h0,h1,hgap⟩ := X.gap
  obtain ⟨k,P,j,h⟩ := exists_expanding_elementary_extensions X.H X.generator X.inv
    X.symmetric X.two h0 h1 (by norm_num : (0 : ℝ) < 1/2) hgap
  let S := fun t => (pairedPowerLabels (X.generator t) k 95).generator
  let Y := fun t => CayleyEdgeExtension (S t) P
  let : ∀ t, Fintype (Y t) := fun t => cayleyEdgeExtensionFintype (S t) P
  let L := fun t => pairedPowerLabels (cayleyExtensionLazyGenerator (S t) P) j 0
  let Z : ExpandingTowerLevel :=
    { I := Bool × ExtensionPairIndex X.I k j 0
      H := Y
      generator := fun t => (L t).generator
      inv := (L 0).inverse
      symmetric := fun t => (L t).generator_inverse
      two := fun t => (h t 0).2.1
      gap := ⟨1/2, by norm_num, by norm_num, fun t => (h t 0).2.2.2.2.2.2.1⟩ }
  refine ⟨Z,⟨Fintype.card (AmplifiedSeedLabel X.I k) + 1,fun t => ?_⟩,gen.next k j 0 P⟩
  obtain ⟨he,_,hi,hsize,hlo,hhi,_⟩ := h t 0
  rw [hi, Nat.card_eq_fintype_card] at hlo hhi
  rw [Nat.card_eq_fintype_card] at hsize
  exact ⟨cayleyEdgeKernel (S t) P, he, inferInstance,
    ⟨cayleyEdgeExtension_quotient (S t) P⟩, hsize,hlo,hhi⟩

inductive Above (X : ExpandingTowerLevel) : ℕ → ExpandingTowerLevel → Prop
  | base : Above X 0 X
  | step {k Y Z} : Above X k Y → Step Y Z → Above X (k+1) Z

open Filter FastLine

def Scalable (X : ExpandingTowerLevel) (k : ℕ) : Prop :=
  Tendsto (fun t => Fintype.card (X.H t)) atTop atTop ∧
  ∀ r : ℕ, 0 < r → ∀ d : ℕ, ∀ᶠ t in atTop, Ready (Fin r) d k (X.H t)

theorem Above.scalable {X Y : ExpandingTowerLevel} {k : ℕ}
    (h : Above X k Y) (base : Scalable X 0) : Scalable Y k := by
  induction h with
  | base => exact base
  | @step k Y Z _ hs ih =>
    obtain ⟨_,step⟩ := hs
    have hg : Tendsto (fun t => Fintype.card (Z.H t)) atTop atTop := by
      apply tendsto_atTop_mono _ ih.1
      intro t
      obtain ⟨_,_,_,_,hsize,_⟩ := step t
      exact hsize
    refine ⟨hg,fun r hr d => ?_⟩
    let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    filter_upwards [ih.2 r hr d,hg.eventually_ge_atTop (threshold (Fin r))] with t ht hb
    obtain ⟨K,two,_,⟨e⟩,_,hlog,_⟩ := step t
    exact nextReady (ht _ K two e hlog) hb

theorem fixedHeight (X : ExpandingTowerLevel) (base : Scalable X 0)
    (gen : AddressLevel.Generated (H := X.H) X.generator 0) (k : ℕ) (R : ℝ) (hR : 0 < R) (hR' : R < 1) :
    ∃ Y : ExpandingTowerLevel, Above X k Y ∧
      (∀ t, Fintype.card (X.H t) ≤ Fintype.card (Y.H t)) ∧
      HasNativeCodeFamily Y.H Y.generator R k := by
  have tower (n : ℕ) : ∃ Y : ExpandingTowerLevel, Above X n Y ∧
      AddressLevel.Generated (H := Y.H) Y.generator n ∧
      ∀ t, Fintype.card (X.H t) ≤ Fintype.card (Y.H t) := by
    induction n with
    | zero => exact ⟨X,.base,gen,fun _ => le_rfl⟩
    | succ n ih =>
      obtain ⟨Y,hy,gy,hsize⟩ := ih
      obtain ⟨Z,hz,gz⟩ := nextLevel Y gy
      refine ⟨Z,.step hy hz,gz,fun t => ?_⟩
      obtain ⟨_,h⟩ := hz
      obtain ⟨_,_,_,_,hle,_⟩ := h t
      exact (hsize t).trans hle
  obtain ⟨Y,hy,gy,hsize⟩ := tower k
  obtain ⟨_,h0,h1,hgap⟩ := Y.gap
  exact ⟨Y,hy,hsize,exists_nativeCodeFamily_of_seeds Y.H Y.generator
    Y.inv Y.symmetric Y.two h0 h1 hgap k gy (hy.scalable base).1 (hy.scalable base).2 R hR hR'⟩

open FreeSeed

variable {I : Type} [Fintype I] [Nonempty I] (u : I → Γ)

private theorem lazyGap {H : ℕ → Type} [∀ t, _root_.Group (H t)] [∀ t, Fintype (H t)]
    (v : ∀ t, I → H t) {κ : ℝ} (hk : 0 < κ) (h1 : κ ≤ 1)
    (hd : ∀ (t : ℕ) (f : H t → ℝ), (∑ x, f x) = 0 →
      ∃ i, κ ^ 2 * sumSquares f ≤ squareDisplacement (Equiv.mulRight (v t i)) f) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ t,
      WalkNormBound (fun i => Equiv.mulRight (lazyCayleyGenerator (v t) i)) lam := by
    let d : ℝ := κ ^ 2 / (2 * Fintype.card I)
    have hc : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
    have hp : 0 < d := by positivity
    have hle : d ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card I)).mpr
      linarith only [hc,pow_le_one₀ hk.le h1 (n := 2)]
    refine ⟨Real.sqrt ((1+(1-d))/2),Real.sqrt_nonneg _,
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith),fun t => ?_⟩
    rw [lazyCayleyGenerator_step]
    apply lazyWalkSteps_norm _ (show -1 ≤ 1-d by linarith)
    intro f hf
    obtain ⟨i,h⟩ := hd t f hf
    let step := fun i => Equiv.mulRight (v t i)
    have hsum : κ ^ 2 * sumSquares f ≤ ∑ j, squareDisplacement (step j) f :=
      h.trans (Finset.single_le_sum (f := fun j => squareDisplacement (step j) f)
        (fun _ _ => sumSquares_nonneg _) (Finset.mem_univ i))
    have hpI := zero_lt_one.trans_le hc
    have hm : κ ^ 2 * sumSquares f / Fintype.card I ≤ meanSquareDisplacement step f :=
      div_le_div_of_nonneg_right hsum hpI.le
    rw [meanSquareDisplacement_eq] at hm
    change (∑ x, f x * walkAverage step f x) ≤ (1-d) * sumSquares f
    have he : κ ^ 2 * sumSquares f / Fintype.card I = 2 * d * sumSquares f := by
      unfold d
      field_simp
    rw [he] at hm
    linarith only [hm]

set_option maxHeartbeats 1500000 in
/-- Turn the uniform displacement estimate into the lazy norm required
by the extension construction. -/
def freeBase (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (h1 : κ ≤ 1) (hd : Displacement u κ) : ExpandingTowerLevel where
  I := Bool × I
  H t := seed (t+2)
  generator t := lazyCayleyGenerator (fun i => project (t+2) (u i))
  inv := (Equiv.refl Bool).prodCongr inv
  symmetric := by
    rintro t ⟨b,i⟩
    cases b <;> simp [lazyCayleyGenerator, hi]
  two t := twoGroup (t+2)
  gap := lazyGap (H := fun t => seed (t+2)) (fun t i => project (t+2) (u i)) hk h1 hd

/-- An unbounded family after k intermediate extensions and the final
Tanner extension, with one simultaneous choice of code, recovery and
low-temperature depth lower bounds. -/
theorem freeFamily (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (h1 : κ ≤ 1) (hd : Displacement u κ)
    (k : ℕ) (R : ℝ) (hR : 0 < R) (hR' : R < 1) :
    ∃ Y : ExpandingTowerLevel, Above (freeBase u inv hi hk h1 hd) k Y ∧
      (∀ t, 2 ^ (t+2) - 2 ≤ Nat.log 2 (Fintype.card (Y.H t))) ∧
      HasNativeCodeFamily Y.H Y.generator R k := by
  have hg : Tendsto (fun t => Fintype.card (seed (t+2))) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro t
    have h := FreeSeed.size (t+2) (by omega)
    have ht : t+2 < 2^(t+2) := Nat.lt_two_pow_self
    exact (show t ≤ Nat.log 2 (Fintype.card (seed (t+2))) by omega).trans (Nat.log_le_self _ _)
  have base : Scalable (freeBase u inv hi hk h1 hd) 0 := by
    refine ⟨hg,fun r hr d => ?_⟩
    let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    filter_upwards [hg.eventually_ge_atTop (threshold (Fin r))] with t ht
    exact seedReady (t+2) d (by omega) ht
  obtain ⟨Y,hy,hs,hfam⟩ := fixedHeight (freeBase u inv hi hk h1 hd) base
    (AddressLevel.generated_seed u inv hi hk hd) k R hR hR'
  exact ⟨Y,hy,fun t => (FreeSeed.size (t+2) (by omega)).trans (Nat.log_mono_right (hs t)),hfam⟩

end ExpandingTowerLevel
end
end QLDPCEncoding
