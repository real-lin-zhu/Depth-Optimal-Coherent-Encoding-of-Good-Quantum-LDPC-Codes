import QLDPCEncoding.IntervalBanks
import QLDPCEncoding.TreeSpace
import QLDPCEncoding.PairBits

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open BinaryAddress TailEvaluation

def slotWidth (m : ℕ) := (m+1)*(m+1)+(2*m+3)

theorem slotWidth_le {m : ℕ} (hm : 4 ≤ m) : slotWidth m+slotWidth m ≤ bankWidth m := by
  unfold slotWidth bankWidth
  nlinarith [Nat.pow_le_pow_left hm 2,
    Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hm 2)]

variable {m L B r d : ℕ} {D : ℝ} {K : Type} [DecidableEq K] {t : K → Task}
    (trees : ∀ i, EvalTree m L D (t i) B) {l : List K}

theorem bankTag_bound (s : Settings m L B (2^m) D) (hb : B ≤ m)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i))
    (a : BankBatch trees l d) (j : l.toFinset) :
    (a.W j).postBank.order.tag.bound ≤ 2^slotWidth m := by
  let e := trees j.val
  have ht := (h j.val).1
  have he := (cachedTree_eq m L B (t j.val)).symm.trans (a.built j)
  have hf := (generatedSpace e he).2
  obtain ⟨c,hc,hm⟩ := e.buildTree_spec
  obtain rfl : c = a.W j := Option.some.inj (hc.symm.trans he)
  obtain ⟨_,_,_,hw,_⟩ := ascent hm
  have hi : e.internal Task.volume ≤ B*(t j.val).volume := by
    have h₁ := e.internalVolume
    have h₂ := mul_le_mul_of_nonneg_right s.hb (Nat.cast_nonneg (t j.val).volume)
    have hx : ((e.internal Task.volume : ℕ) : ℝ) ≤ B*((t j.val).volume : ℝ) := by
      apply le_of_mul_le_mul_left _ s.pos
      linarith [mul_nonneg s.pos.le (Nat.cast_nonneg (e.internal Task.volume) : (0:ℝ) ≤ _)]
    exact_mod_cast hx
  apply le_trans hf
  rw [WireOrder.length,slotWidth,pow_add]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul
    (Nat.succ_le_succ ht) (Nat.succ_le_succ hb)))
  apply (hw.trans (Nat.mul_le_mul_left 5 hi)).trans
  rw [two_mul,pow_add,pow_add]
  have ha : B ≤ 2^m := hb.trans Nat.lt_two_pow_self.le
  have hv : (t j.val).volume ≤ 2^m := Nat.pow_le_pow_right (by decide) ht
  exact (Nat.mul_le_mul (by decide : 5 ≤ 2^3) (Nat.mul_le_mul ha hv)).trans_eq (by ring)

def bankPair (m i j : ℕ) := pairBits (bankWidth m) i j

theorem bankPair_spec (hm : 4 ≤ m) (i j : ℕ) (hi : i < 2^slotWidth m) (hj : j < 2^slotWidth m) :
    Nat.pair i j < 2^bankWidth m ∧
    (bankPair m i j).value = digits (bankWidth m) (Nat.pair i j) ∧
    (bankPair m i j).work ≤ 24*(1+bankWidth m)^2 := by
  have hs := slotWidth_le hm
  have ht : 2^slotWidth m ≤ 2^bankWidth m := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨(pair_lt_pow hi hj).trans_le (Nat.pow_le_pow_right (by decide) hs),
    pairBits_spec _ _ _ (hi.trans_le ht) (hj.trans_le ht)⟩

theorem scratchKey_spec [Fintype K] (s : Settings m L B (2^m) D) (hb : B ≤ m) (hm : 4 ≤ m)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m)
    (o : VisitOrder K) (u : VisitIndex o) (a : BankBatch trees l d)
    (p : Scratch (fun i => (a.W i).postBank)) :
    let key : ↥l.toFinset ↪ ℕ := ⟨fun i => u.labels.code i.val,
      fun _ _ e => Subtype.ext (u.labels.code.injective e)⟩
    let z := bankPair m (key p.1 + 1) ((a.W p.1).postBank.order.tag.encode p.2).val
    let k := portKey (fun i => (a.W i).postBank) key (.inr p)
    k < 2^bankWidth m ∧ z.value = digits (bankWidth m) k ∧
      z.work ≤ 24*(1+bankWidth m)^2 := by
  intro key z k
  apply bankPair_spec hm
  · have hk : key p.1 < o.items.length := (u.labels.tag.encode p.1.val).isLt
    have ho : o.items.length ≤ 2^m := by
      rw [visitLength]
      apply le_trans _ hv
      calc
        _ = ∑ _i : K, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_two_pow
    have hh : 2^m < 2^slotWidth m :=
      Nat.pow_lt_pow_right (by decide) (by unfold slotWidth; omega)
    exact (show key p.1 + 1 ≤ 2^m from hk.trans_le ho).trans_lt hh
  · exact ((a.W p.1).postBank.order.tag.encode p.2).isLt.trans_le
      (bankTag_bound trees s hb h a p.1)

end QLDPCEncoding.AdditiveFFT.EvalTree
