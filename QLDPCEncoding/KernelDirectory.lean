import QLDPCEncoding.BranchDirectory

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection
variable {I G A K : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Group G] [CommGroup K] [Fintype K] [DecidableEq K] {m : ℕ}

def kernelRate (m : ℕ) := 2*forestRate m m m+1000

def kernelBase (A K : Type) [Fintype A] [Fintype K] (m : ℕ) :=
  1+channels A (Fin m)+2^m+Fintype.card A+Fintype.card K+Fintype.card (A × K)

set_option maxHeartbeats 1200000 in
theorem kernel_visits (k : ℕ) (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) {result : KernelPair I G A}
    (hr : kernelLayers k hz layout jo e go ts x = some result) :
    (∀ j, visits (result.1 j) ≤
      (20*kernelRate m+512)*(kernelBase A K m+slots (result.1 j))) ∧
    (∀ b, visits (result.2 b) ≤ 10*visits b+
      (20*kernelRate m+512)*(kernelBase A K m+slots (result.2 b))) := by
  let z := 2^(k+1)
  let p := Nat.clog 2 (Fintype.card A*(m+1))
  have hp : channels A (Fin m) ≤ 2^p := by
    rw [channels,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  have hm : 1 ≤ m := (Nat.zero_le _).trans_lt hz
  have hg : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-((m-z)/2 : ℕ) := by
    have h : (2:ℝ)*((m-z)/2 : ℕ) + z ≤ m := by exact_mod_cast (show 2*((m-z)/2)+z ≤ m by omega)
    have heq : (z:ℝ) = (2:ℝ)^(k+1) := by simp [z]
    linarith
  unfold kernelLayers at hr
  dsimp only at hr
  obtain ⟨l,hl,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨h,hh,hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  obtain ⟨lo,hi⟩ := tails m z hz.le
  have bl := tail_layers_visits (lowSet m z) (Equiv.refl _) hm rfl rfl hg jo x hp e
    (.low lo.1 lo.2) hl
  have bh := tail_layers_visits (highSet m z) (Equiv.refl _) hm rfl rfl hg jo x hp e
    (.high hi.1 hi.2) hh
  let v := (WireOrder.masks (Equiv.refl (Fin m))).toVisitOrder
  let ko : VisitOrder K := ⟨v.items.map e,v.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,v.all _,e.apply_symm_apply y⟩⟩
  let o := ((WireOrder.numbered jo).pairs (WireOrder.labels ko)).toVisitOrder
  let a := relabelRows layout.symm (sparseRows go ts)
  have ha : visits a = 1 := rfl
  have pair (y : TailImage (A × K)) (hs : slots l+slots h ≤ slots y) :
      visits l + visits h ≤ 2*(kernelRate m*(kernelBase A K m+slots y)) := by
    rw [two_mul]
    apply Nat.add_le_add
    · exact bl.trans (Nat.mul_le_mul_left _ (by unfold kernelBase slots at *; omega))
    · exact bh.trans (Nat.mul_le_mul_left _ (by unfold kernelBase slots at *; omega))
  have hpow : 1 ≤ (2:ℕ)^m := Nat.one_le_two_pow
  constructor
  · intro j
    let y := seedRows o a l h j k
    change visits y ≤ (20*kernelRate m+512)*(kernelBase A K m+slots y)
    have ht := pair y (seed_slots o a l h j k)
    apply (seed_visits o a l h j k).trans
    rw [ha,add_mul, mul_assoc]
    unfold kernelBase y at *
    omega
  · intro b
    let y := recursiveRows o a l h (columns ko b) k
    change visits y ≤ 10*visits b+(20*kernelRate m+512)*(kernelBase A K m+slots y)
    have hs : slots l+slots h+slots (columns ko b) ≤ slots y :=
      recursive_slots o a l h (columns ko b) k
    have ht := pair y (by omega)
    have hc := columns_visits b ko
    apply (recursive_visits o a l h (columns ko b) k).trans
    rw [ha,add_mul, mul_assoc]
    unfold kernelBase y at *
    omega

theorem kernel_slots (k : ℕ) (hz : 2^(k+1) < m)
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) {result : KernelPair I G A}
    (hr : kernelLayers k hz layout jo e go ts x = some result) (b : TailImage A) :
    slots b ≤ slots (result.2 b) := by
  unfold kernelLayers at hr
  dsimp only at hr
  obtain ⟨l,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨h,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  let v := (WireOrder.masks (Equiv.refl (Fin m))).toVisitOrder
  let ko : VisitOrder K := ⟨v.items.map e,v.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,v.all _,e.apply_symm_apply y⟩⟩
  let o := ((WireOrder.numbered jo).pairs (WireOrder.labels ko)).toVisitOrder
  let a := relabelRows layout.symm (sparseRows go ts)
  have hk : slots b ≤ slots (columns ko b) := by
    rw [slots_eq,slots_eq]
    change _ ≤ Fintype.card (K × b.1.carrier)
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  exact hk.trans ((Nat.le_add_left _ _).trans (recursive_slots o a l h (columns ko b) k))

end QLDPCEncoding.FastLine
