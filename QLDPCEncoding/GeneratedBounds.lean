import QLDPCEncoding.BundleEncoder
import QLDPCEncoding.StageEncoder

namespace QLDPCEncoding.AddressLevel.Recipe.Bundle
open FastLine Filter

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]
  {L : PairedLabels A G} {H J : Matrix C A Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot L.reverseTranslations J)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

set_option maxHeartbeats 1000000 in
theorem Scheduled.bounds [Nonempty A] (k : ℕ)
    {result : Option (List (List (CNOT (Face A A G))))}
    (hs : Scheduled P Q KA KB k result)
    (ε : ℝ)
    (hscale : let N := Fintype.card (Face A A G)
              ∀ m f : ℕ, m ≤ Nat.log 2 N →
              (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 →
              ((encoderConstant (Fintype.card C) (Fintype.card A) k*N*(1+f):ℕ):ℝ) ≤
                N * Real.log N ^ ((1/2:ℝ)+ε)) :
    let N := Fintype.card (Face A A G)
    ∃ ls, result = some ls ∧
      ((Nat.card (systematicXSites P Q) + ls.flatten.length : ℕ) : ℝ) ≤
        N * Real.log N ^ ((1/2:ℝ)+ε) ∧
      ((1 + ls.length : ℕ) : ℝ) ≤
        4*encoderConstant (Fintype.card C) (Fintype.card A) k * Real.log N := by
  intro N
  let Δ := Fintype.card A
  let r := Fintype.card C
  let g := Fintype.card G
  let v := r*(Δ-r)*Δ
  let c := encoderConstant r Δ k
  have hd : 0 < Δ := Fintype.card_pos
  have hn : g ≤ N := by
    unfold N
    simp only [Face,Fintype.card_prod,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hd)
  obtain ⟨ls,a,b,he,ha,hb,_,_,_,_,hg',hd'⟩ := hs
  obtain ⟨ma,fa,hma,hga,_,hfa,_,ga,da⟩ := ha
  obtain ⟨mb,fb,hmb,hgb,_,hfb,_,gb,db⟩ := hb
  let m := max ma mb
  let f := max fa fb
  have hm : 2^256 ≤ m := hma.trans (le_max_left _ _)
  have hm' : m ≤ Nat.log 2 N := (max_le hga hgb).trans (Nat.log_monotone hn)
  have hf : (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 := by
    unfold f
    rw [Nat.cast_max]
    apply max_le
    · apply hfa.trans
      have h : ma ≤ m := le_max_left _ _
      have hl : Nat.clog 2 (ma+2) ≤ Nat.clog 2 (m+2) := Nat.clog_le_of_le_pow
        ((Nat.add_le_add_right h _).trans (Nat.le_pow_clog (by decide) _))
      gcongr
    · apply hfb.trans
      have h : mb ≤ m := le_max_right _ _
      have hl : Nat.clog 2 (mb+2) ≤ Nat.clog 2 (m+2) := Nat.clog_le_of_le_pow
        ((Nat.add_le_add_right h _).trans (Nat.le_pow_clog (by decide) _))
      gcongr
  replace ga := ga.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_max_left fa fb) 1))
  replace gb := gb.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_max_right fa fb) 1))
  replace da := da.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_max_left ma mb) 1))
  replace db := db.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_max_right ma mb) 1))
  refine ⟨ls,he,?_,?_⟩
  · apply le_trans _ (hscale m f hm' hf)
    apply Nat.cast_le.mpr
    apply hg'.trans
    rw [mul_assoc _ g] at ga gb
    rw [mul_assoc c N]
    let w := Δ^2+2*Δ*(2*v+2*r+Δ^2)
    apply (collectCosts Δ _ _ _ _ _ w ga gb
      (Nat.mul_le_mul_left w (Nat.le_mul_of_pos_right g (by omega : 0 < 1+f)))).trans
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ hn)
  · have hx := depthScale m N hm' (lt_of_lt_of_le Fintype.card_pos hn)
    have ht : 1+(m:ℝ) ≤ 4*Real.log N := by
      have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    have hu : 1+ls.length ≤ c*(1+m) := by
      let w := 1+2*Δ*(2*v+2)+2*Δ^2
      apply hd'.trans
      apply (collectCosts Δ _ _ _ _ _ w da db (Nat.le_mul_of_pos_right w (by omega : 0 < 1+m))).trans
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    apply (Nat.cast_le.mpr hu).trans
    push_cast
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg c)).trans_eq (by unfold c r Δ; ring)

end QLDPCEncoding.AddressLevel.Recipe.Bundle
