import QLDPCEncoding.TailSpace
import QLDPCEncoding.KernelDirectory

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection WireOrder

def spaceFactor (m : ℕ) := 2*forestFactor m m*3

theorem spaceFactor_mono : Monotone spaceFactor := by
  intro a b hab
  unfold spaceFactor forestFactor treeFactor
  gcongr <;> omega

section
variable {I : Type} [Fintype I] [DecidableEq I] (o : VisitOrder I)
    (a l h : TailImage I) {b : ℕ} (hb : 1 ≤ b)
    (ha : a.1.order.Fits b) (hl : l.1.order.Fits b) (hh : h.1.order.Fits b)

include hb ha hl hh in
theorem branch_space (k : ℕ) :
    (∀ j, (seedRows o a l h j k).1.order.Fits b) ∧
    (∀ z : TailImage I, z.1.order.Fits b → (recursiveRows o a l h z k).1.order.Fits b) := by
  have ho := (labels_fit o).mono hb
  constructor
  · intro j
    simp only [seedRows,correctionRows,dyadicRows,sumRows,thenRows,unitRows,
      Bank.append,Bank.ordered,Bank.empty]
    repeat' first | exact ha | exact hl | exact hh | exact ho | exact fitsEmpty | apply Fits.append
  · intro z hz
    simp only [recursiveRows,correctionRows,dyadicRows,sumRows,thenRows,unitRows,
      Bank.append,Bank.ordered,Bank.empty]
    repeat' first | exact ha | exact hl | exact hh | exact ho | exact hz | exact fitsEmpty | apply Fits.append

end

variable {I G A K : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Group G] [CommGroup K] [Fintype K] [DecidableEq K] {m : ℕ}

set_option maxHeartbeats 1200000 in
theorem kernel_space (k : ℕ) (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) {result : KernelPair I G A}
    (hr : kernelLayers k hz layout jo e go ts x = some result) :
    ∀ v, m ≤ v →
    (∀ j, (result.1 j).1.order.Fits (spaceFactor v)) ∧
    (∀ b : TailImage A, b.1.order.Fits (spaceFactor v) → (result.2 b).1.order.Fits (spaceFactor v)) := by
  intro v hv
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
  have bl := tail_layers_space (lowSet m z) (Equiv.refl _) hm rfl rfl hg jo x hp e
    (.low lo.1 lo.2) hl
  have bh := tail_layers_space (highSet m z) (Equiv.refl _) hm rfl rfl hg jo x hp e
    (.high hi.1 hi.2) hh
  let masksOrder := (WireOrder.masks (Equiv.refl (Fin m))).toVisitOrder
  let ko : VisitOrder K := ⟨masksOrder.items.map e,masksOrder.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,masksOrder.all _,e.apply_symm_apply y⟩⟩
  let o := ((WireOrder.numbered jo).pairs (WireOrder.labels ko)).toVisitOrder
  let a := relabelRows layout.symm (sparseRows go ts)
  have hp' : 1 ≤ spaceFactor v := by
    apply Nat.succ_le_iff.mpr
    unfold spaceFactor forestFactor treeFactor
    positivity
  have ha : a.1.order.Fits (spaceFactor v) := fitsEmpty
  obtain ⟨hs,hr⟩ := branch_space o a l h hp' ha (bl.mono (spaceFactor_mono hv)) (bh.mono (spaceFactor_mono hv)) k
  exact ⟨hs,fun b hb => hr (columns ko b) ((labels_fit ko).product hb)⟩

end QLDPCEncoding.FastLine
