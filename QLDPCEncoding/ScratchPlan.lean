import QLDPCEncoding.ScratchTree
import QLDPCEncoding.RestoreBudget
import QLDPCEncoding.BankKeyBits

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open TailEvaluation FastLine.NumericRows
variable {m L B d : ℕ} {D : ℝ} {K : Type} [DecidableEq K] {t : K → Task}
    (trees : ∀ i, EvalTree m L D (t i) B)

def BankPlan.tags : {bs : List (List K)} → BankPlan trees d bs → Prop
  | _,.nil => True
  | _,.cons a z =>
    (∀ i, ∃ f : ScratchWords (a.W i).postBank.order (40+10*B),
      ∀ x, let y := f.run (bankWidth m) x
           y.value = digits (bankWidth m) (((a.W i).postBank.order.tag.encode x).val) ∧
           y.work ≤ m^21) ∧ tags z

theorem planTags {r : ℕ} (s : Settings m L B (2^m) D) (hm : 4 ≤ m) (hb : B ≤ m)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) {bs : List (List K)}
    (plan : BankPlan trees d bs) : BankPlan.tags trees plan := by
  induction plan with
  | nil => trivial
  | cons a z ih =>
    refine ⟨?_,ih⟩
    intro i
    obtain ⟨f⟩ := treeScratchWords B ((cachedTree_eq ..).symm.trans (a.built i))
    refine ⟨f,fun x => ?_⟩
    have hw := (bankTag_bound trees s hb h a i).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans (slotWidth_le hm)))
    obtain ⟨he,hc⟩ := f.spec (bankWidth m) hw x
    refine ⟨he,hc.trans ?_⟩
    calc
      _ ≤ (m*90)*(1+(bankWidth m+1))^2 := by gcongr <;> omega
      _ = m*recordPrice (bankWidth m) := by rw [mul_assoc]; rfl
      _ ≤ m*m^20 := Nat.mul_le_mul_left _ (restorePrice_le hm)
      _ = m^21 := (pow_succ' m 20).symm

end QLDPCEncoding.AdditiveFFT.EvalTree
