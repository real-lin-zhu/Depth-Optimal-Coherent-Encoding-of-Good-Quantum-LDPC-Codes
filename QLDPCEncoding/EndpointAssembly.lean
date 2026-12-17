import QLDPCEncoding.PortCharge
import QLDPCEncoding.SupportTrace

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection

variable {I G A K : Type} [Group G] [DecidableEq I] [DecidableEq G]
    [Fintype A] [DecidableEq A] [CommGroup K] [Fintype K] [DecidableEq K]
    {m : ℕ} (k : ℕ) (hz : 2^(k+1) < m)
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) (out : Fin (Fintype.card A*2^m) ≃ I × G)

set_option maxHeartbeats 1800000 in
theorem endpointAssembly (hm : 2 ≤ m)
    (hg : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (hj : 1 ≤ Fintype.card A) (hupp : Fintype.card A ≤ m^2)
    {base : ℕ} (pool : NumericRows.PoolBudget jo x base) {result : KernelPair I G A}
    (hr : kernelLayers k hz layout jo e go ts x = some result)
    {t : EndpointKernel} (ht : endpointKernel k hz layout jo e go ts x out = some t) :
    ∃ l h : TailImage (A × K),
      let o := kernelLabels jo (Equiv.refl _) e
      let z := NumericRows.emitAssembly layout jo e go ts out
        (NumericRows.ofRows o l) (NumericRows.ofRows o h) k
      t.seed = z.1 ∧ t.recurse = z.2 ∧ NumericRows.SupportBudget
        (NumericRows.ofRows o l) (NumericRows.ofRows o h)
          (t.supportWork + middleCharge m (Fintype.card A) + base) (Fintype.card A*2^m) := by
  let z := 2^(k+1)
  let p := Nat.clog 2 (Fintype.card A*(m+1))
  have hp : channels A (Fin m) ≤ 2^p := by
    rw [channels,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  unfold kernelLayers at hr
  dsimp only at hr
  obtain ⟨l,hl,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨h,hh,hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  obtain ⟨lo,hi⟩ := tails m z hz.le
  obtain ⟨u,hu,hvu,_⟩ := tailPass_spec jo e x hp (lowOrder m z)
    (dualCutoff (fun s : Finset (Fin m) => s.card < (m-z+1)/2)) (.low lo.1 lo.2) (cutoff_eq _) (dualCutoff_eq _) hl
  obtain ⟨v,hv,hvv,_⟩ := tailPass_spec jo e x hp (highOrder m z)
    (dualCutoff (fun s : Finset (Fin m) => (m-z+1)/2+z ≤ s.card)) (.high hi.1 hi.2) (cutoff_eq _) (dualCutoff_eq _) hh
  have hd : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-((m-z)/2 : ℕ) := by
    have hz' : z < m := hz
    have hh' : (2:ℝ)*((m-z)/2 : ℕ) + z ≤ m := by
      exact_mod_cast (show 2*((m-z)/2)+z ≤ m by omega)
    have heq : (z:ℝ) = (2:ℝ)^(k+1) := by simp [z]
    linarith only [hg,hh',heq]
  obtain ⟨cl,tl,bl⟩ := NumericRows.supportTrace_spec jo e x hp (.low lo.1 lo.2)
    hm hd hj hupp rfl hl (cutoff_eq _) (dualCutoff_eq _) hu
  obtain ⟨cu,tu,bu⟩ := NumericRows.supportTrace_spec jo e x hp (.high hi.1 hi.2)
    hm hd hj hupp rfl hh (cutoff_eq _) (dualCutoff_eq _) hv
  unfold endpointKernel endpointFrom at ht
  dsimp only at ht
  rw [hu,hv] at ht
  cases ht
  refine ⟨l,h,?_⟩
  dsimp only
  obtain ⟨cp,tp,bp⟩ := pool
  refine ⟨?_,?_,_,.both jo x tp tl tu,?_⟩
  · rw [← hvu,← hvv]; rfl
  · rw [← hvu,← hvv]; rfl
  · have hh := halfMiddle_le m (Fintype.card A)
    change TailEvaluation.inputAllowance m (Fintype.card A) + NumericRows.headerWork m (Fintype.card A) +
      2*(halfMiddle m (Fintype.card A) p + matrixAllowance m (Fintype.card A)) ≤ _ at hh
    intro w hw
    have hm' : m ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ hj).trans hw)
    have hprice : (44+Fintype.card A)+(13+2*m) ≤ NumericRows.recordPrice w := by
      unfold NumericRows.recordPrice
      nlinarith
    rw [mul_comm _ (NumericRows.recordPrice w)]
    apply le_trans _ (Nat.mul_le_mul_right _ hprice)
    rw [mul_add,mul_add,mul_add]
    simp only [add_mul] at bl bu ⊢
    omega

namespace NumericRows

omit [Fintype K] in
theorem childExtent (l h y : NumericRows) :
    extent (Fintype.card A) y ≤ extent (Fintype.card A*2^m)
      ((emitAssembly layout jo e go ts out l h k).2 y).value := by
  rw [((emitAssembly_spec layout jo e go ts out l h k).2 y).1]
  exact recurse_extent _ _ _ _ _ _ k (by positivity)

end NumericRows
end QLDPCEncoding.FastLine
