import QLDPCEncoding.AddressPolynomial

namespace QLDPCEncoding.AddressLevel
open FreeSeed FreeSeed.Arithmetic ExpandingTowerLevel

variable {I : Type} {H : ℕ → Type} [∀ t, Group (H t)]

/-- The seed realizes the published family and each extension has
at least one free binary coordinate per quotient address. -/
def Recipe.Sound {I : Type} : Recipe I → Prop
  | .base order g one =>
    ∀ t : ℕ, ∃ B, (Recipe.base order g one).run t = some B ∧
      ∃ e : B.X ≃ seed (t+2), B.ops.Models e
  | @Recipe.next _ _ a c p _ _ _ _ _ _ => p.Sound ∧ 2*c+1 ≤ a

def Generated (s : ∀ t, I → H t) (height : ℕ) : Prop :=
  ∃ R : Recipe I, R.height = height ∧ R.Sound ∧
    ∀ t : ℕ, ∃ B, R.run t = some B ∧ B.Represents (s t) ∧ R.Bounded t B

theorem generated_seed [Fintype I] [Nonempty I] (u : I → Γ) (inv : Equiv.Perm I)
    (hi : ∀ i, u (inv i) = (u i)⁻¹) {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ) :
    Generated (H := fun t => seed (t+2))
      (fun t => lazyCayleyGenerator (fun i => project (t+2) (u i))) 0 := by
  let order := (Fintype.equivFin I).symm
  let g := fun i => support (u i).val.val
  refine ⟨.base order g (support 1),rfl,?_⟩
  suffices h : ∀ t : ℕ, ∃ B, (Recipe.base order g (support 1)).run t = some B ∧
      B.Represents (lazyCayleyGenerator (fun i => project (t+2) (u i))) ∧
      (Recipe.base order g (support 1)).Bounded t B by
    refine ⟨?_,h⟩
    rw [Recipe.Sound]
    intro t
    obtain ⟨B,hB,⟨e,ho,_⟩,_⟩ := h t
    exact ⟨B,hB,e,ho⟩
  intro t
  obtain ⟨z,hz,hw,hp,e,ho,hv⟩ := fromLevel_ops u order inv hi hk hd t
  let B := Recipe.initial g (support 1) (t+2) z.value.1 z.value.2 hp
  let Z : Built (Bool × I) :=
    ⟨B,Recipe.initialMeter order g (support 1) (t+2) z.value.1 z.value.2 hp,
      z.work,z.value.1.length,le_rfl,0,Recipe.initialDigits g (support 1) (t+2) z.value.1 z.value.2 hp⟩
  have he : (Recipe.base order g (support 1)).build t = some Z := by
    rw [Recipe.build]
    unfold g
    rw [hz]
    simp only [dif_pos hp]
    rfl
  refine ⟨B,by rw [Recipe.run,he]; rfl,⟨e,ho,?_⟩,Z,he,rfl,by simp [Recipe.height],?_⟩
  · rintro ⟨b,i⟩
    cases b
    · exact ho.unit
    · exact hv i
  · intro n hn
    let N := Fintype.card (seed (t+2))
    have heq : z.value.1.length = N :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr e)
    change z.value.1.length ≤ n at hn
    have hN : N ≤ n := heq ▸ hn
    have hl : Nat.log 2 N + 2 ≤ n+2 := Nat.add_le_add_right ((Nat.log_le_self _ _).trans hN) _
    have hm : (words (t+2)).length ≤ n+2 := by
      have hsize := FreeSeed.size (t+2) (by omega)
      have := length_words (t+2)
      unfold N at hl
      omega
    rw [Recipe.limit]
    apply Nat.add_le_add (hw.trans ?_) ?_
    · unfold stepBudget tableBudget roundBudget scanBudget
      dsimp only [Recipe.inputSize,g]
      gcongr
    · change Recipe.seedCalls z.value.1.length (words (t+2)).length _ ≤ _
      unfold Recipe.seedCalls inverseCost productCost
      dsimp only
      gcongr

set_option maxHeartbeats 1000000 in
theorem Generated.next [Fintype I] [Nonempty I] [∀ t, Fintype (H t)]
    {s : ∀ t, I → H t} {height : ℕ} (hs : Generated s height)
    (k j m : ℕ) (P : Bits (AmplifiedSeedLabel I k) →ₗ[Bit] Bits (AmplifiedSeedCheck I k)) :
    let v := fun t => (pairedPowerLabels (s t) k 95).generator
    Generated (H := fun t => CayleyEdgeExtension (v t) P)
      (fun t => (pairedPowerLabels (cayleyExtensionLazyGenerator (v t) P) j m).generator)
      (height+1) := by
  classical
  intro v
  obtain ⟨R,hR,hok,hr⟩ := hs
  let u := (Fintype.equivFin (AmplifiedSeedLabel I k)).symm
  let w := Equiv.refl (AmplifiedSeedCheck I k)
  let M := LinearMap.toMatrix' P
  have hM : Matrix.toLin' M = P := Matrix.toLin'_toMatrix' _
  have hsize : 2*(64 * Fintype.card I ^ (2 ^ k))+1 ≤ Fintype.card (AmplifiedSeedLabel I k) := by
    simp only [AmplifiedSeedLabel,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      card_walkPowerLabel]
    have : 0 < Fintype.card I ^ (2 ^ k) := pow_pos Fintype.card_pos _
    omega
  refine ⟨.next R k j m u w M,congrArg Nat.succ hR,by rw [Recipe.Sound]; exact ⟨hok,hsize⟩,fun t => ?_⟩
  obtain ⟨B,_,hv,hcost⟩ := hr t
  have hnext := hcost.next k j m u w M hsize
  refine ⟨((B.paired k 95).extend u w M).paired j m,?_,?_,hnext⟩
  · obtain ⟨Z,hZ,he,_⟩ := hnext
    rw [Recipe.run,hZ,Option.map_some,he]
  have step := (B.paired k 95).extend_spec (B.paired_spec hv k 95) u w M
  rw [hM] at step
  exact paired_spec _ step j m

end QLDPCEncoding.AddressLevel
