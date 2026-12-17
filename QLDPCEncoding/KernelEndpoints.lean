import QLDPCEncoding.NumericAssembly
import QLDPCEncoding.KernelTailPass

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection

/-- The support passes are shared between the two branch programs. -/
structure EndpointKernel where
  seed : ℕ → Counted NumericRows
  recurse : NumericRows → Counted NumericRows
  supportWork : ℕ

variable {I G A K : Type} [Group G] [DecidableEq I] [DecidableEq G]
    [Fintype A] [DecidableEq A] [CommGroup K] [Fintype K] [DecidableEq K]
    {m : ℕ} (k : ℕ) (hz : 2^(k+1) < m)
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) (out : Fin (Fintype.card A*2^m) ≃ I × G)

def endpointFrom (data : TailEvaluation.RankData (Fin m) A) (a : NumericRows) : Option EndpointKernel := do
  let z := 2^(k+1)
  let p := Nat.clog 2 (Fintype.card A*(m+1))
  have hp : channels A (Fin m) ≤ 2^p := by
    rw [channels,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  let h := tails m z hz.le
  let l ← tailPass jo e hp (lowOrder m z)
    (dualCutoff (fun s : Finset (Fin m) => s.card < (m-z+1)/2)) (.low h.1.1 h.1.2) data
  let r ← tailPass jo e hp (highOrder m z)
    (dualCutoff (fun s : Finset (Fin m) => (m-z+1)/2+z ≤ s.card)) (.high h.2.1 h.2.2) data
  let t := NumericRows.emitFrom layout jo e out a l.value r.value k
  return ⟨t.1,t.2,l.work+r.work⟩

def endpointKernel : Option EndpointKernel :=
  let o := kernelEnum jo (Equiv.refl _) e
  endpointFrom k hz layout jo e out (TailEvaluation.rankData (cardOrder (Equiv.refl _)) x) (NumericRows.translations (o.trans layout) go ts)

theorem passBudget_mono {g d g' d' : ℕ} (hg : g ≤ g') (hd : d ≤ d') :
    passBudget m g d ≤ passBudget m g' d' := by
  unfold passBudget passWidth
  gcongr

section
variable {X : Type} [Fintype X] [DecidableEq X] (o : VisitOrder X)
    (a l h y : TailImage X)

omit [Fintype X] [DecidableEq X] in
theorem plus_size (u v : TailImage X) :
      (sumRows u v).2.flatten.length = u.2.flatten.length+v.2.flatten.length ∧
      (sumRows u v).2.length = u.2.length+v.2.length := by
    unfold sumRows
    dsimp only
    erw [List.flatten_append,List.length_append,CNOT.embedLayers_gateCount,
      CNOT.embedLayers_gateCount,List.length_append,CNOT.embedLayers_depth,CNOT.embedLayers_depth]
    exact ⟨rfl,rfl⟩

theorem then_size (u v : TailImage X) :
      v.2.flatten.length ≤ (thenRows o u v).2.flatten.length ∧
      v.2.length ≤ (thenRows o u v).2.length := by
    unfold thenRows
    dsimp only
    erw [CleanAddition.composeLayers,List.flatten_append,List.flatten_append,
      List.length_append,List.length_append,CNOT.embedLayers_gateCount,
      CNOT.embedLayers_gateCount,List.length_append,List.length_append,CNOT.embedLayers_depth,
      CNOT.embedLayers_depth]
    omega

theorem correction_size :
    let t := correctionRows o a l y h
    l.2.flatten.length+h.2.flatten.length ≤ t.2.flatten.length ∧
    l.2.length+h.2.length ≤ t.2.length := by
  let w := sumRows (unitRows o) (thenRows o l a)
  let v := thenRows o w y
  let e := sumRows w (thenRows o v a)
  obtain ⟨hg,hd⟩ := then_size o e h
  change _ ≤ (sumRows (sumRows l v) (thenRows o e h)).2.flatten.length ∧
    _ ≤ (sumRows (sumRows l v) (thenRows o e h)).2.length
  rw [(plus_size _ _).1,(plus_size _ _).2,(plus_size l v).1,(plus_size l v).2]
  omega

end

set_option maxHeartbeats 800000 in
private theorem assembly_budget {X : Type} [DecidableEq X] (o : VisitOrder X)
    (y : TailImage X) (a : NumericRows) (r s : ℕ)
    (he : a = NumericRows.ofRows o y) (hr : r ≤ 19*a.volume)
    (hs : s ≤ 2*passBudget m y.2.flatten.length y.2.length) :
    r+s ≤ 3*passBudget m y.2.flatten.length y.2.length := by
  rw [he,NumericRows.volume_ofRows] at hr
  have h : r ≤ passBudget m y.2.flatten.length y.2.length := by
    refine hr.trans ?_
    unfold passBudget
    rw [mul_comm 19]
    exact Nat.mul_le_mul (by have := Nat.one_le_two_pow (n := m); omega) ((by decide : 19 ≤ 64).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  omega

theorem endpointKernel_spec {result : KernelPair I G A}
    (hr : kernelLayers k hz layout jo e go ts x = some result) :
    ∃ t, endpointKernel k hz layout jo e go ts x out = some t ∧
      (∀ j, let y := result.1 j
        (t.seed j).value = NumericRows.ofRows (numericOrder out) y ∧
        (t.seed j).work+t.supportWork ≤ 3*passBudget m y.2.flatten.length y.2.length) ∧
      (∀ b, let y := result.2 b
        (t.recurse (NumericRows.ofRows (numericOrder jo) b)).value =
          NumericRows.ofRows (numericOrder out) y ∧
        (t.recurse (NumericRows.ofRows (numericOrder jo) b)).work+t.supportWork ≤ 3*passBudget m y.2.flatten.length y.2.length) := by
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
  obtain ⟨u,hu,hvu,hwu⟩ := tailPass_spec jo e x hp (lowOrder m z)
    (dualCutoff (fun s : Finset (Fin m) => s.card < (m-z+1)/2)) (.low lo.1 lo.2) (cutoff_eq _) (dualCutoff_eq _) hl
  obtain ⟨v,hv,hvv,hwv⟩ := tailPass_spec jo e x hp (highOrder m z)
    (dualCutoff (fun s : Finset (Fin m) => (m-z+1)/2+z ≤ s.card)) (.high hi.1 hi.2) (cutoff_eq _) (dualCutoff_eq _) hh
  let ko := kernelOrder (Equiv.refl _) e
  let o := kernelLabels jo (Equiv.refl _) e
  let a := relabelRows layout.symm (sparseRows go ts)
  have cost (y : TailImage (A × K)) :
      let b := relabelRows layout (correctionRows o a l y h)
      u.work+v.work ≤ 2*passBudget m b.2.flatten.length b.2.length := by
    obtain ⟨hg,hd⟩ := correction_size o a l h y
    simp only [relabelRows,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth]
    rw [two_mul]
    exact Nat.add_le_add
      (hwu.trans (passBudget_mono ((Nat.le_add_right _ _).trans hg) ((Nat.le_add_right _ _).trans hd)))
      (hwv.trans (passBudget_mono ((Nat.le_add_left _ _).trans hg) ((Nat.le_add_left _ _).trans hd)))
  obtain ⟨h₁,h₂⟩ := NumericRows.assemble_spec layout jo e go ts out l h k
  unfold endpointKernel endpointFrom
  dsimp only
  rw [hu,hv]
  let t := NumericRows.emitAssembly layout jo e go ts out u.value v.value k
  refine ⟨⟨t.1,t.2,u.work+v.work⟩,rfl,?_⟩
  unfold t
  rw [hvu,hvv]
  obtain ⟨hs,hr⟩ := NumericRows.emitAssembly_spec layout jo e go ts out
    (NumericRows.ofRows o l) (NumericRows.ofRows o h) k
  constructor
  · intro j
    obtain ⟨hv,hw⟩ := hs j
    exact ⟨hv.trans (h₁ j).symm,assembly_budget _ _ _ _ _ (h₁ j).symm hw
      (cost (dyadicRows o a (j+k)))⟩
  · intro b
    obtain ⟨hv,hw⟩ := hr (NumericRows.ofRows (numericOrder jo) b)
    exact ⟨hv.trans (h₂ b).symm,assembly_budget _ _ _ _ _ (h₂ b).symm hw
      (cost (thenRows o (dyadicRows o (thenRows o (columns ko b) a) k) (columns ko b)))⟩

end QLDPCEncoding.FastLine
