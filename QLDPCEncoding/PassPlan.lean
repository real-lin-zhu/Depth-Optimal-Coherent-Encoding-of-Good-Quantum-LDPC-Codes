import QLDPCEncoding.PassCosts

namespace QLDPCEncoding.AdditiveFFT
open Finset EvalTree

variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q r : ℕ} {D : ℝ}

def passStage (m L B : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  let cs := u.cache fun i => cachedTree m L B (t i)
  (o.items.map fun i => ((cs i).map (fun c => c.passWork L B B)).getD 0).sum

def passFactor (L B : ℕ) :=
  passReads L B*(B+1) + (B+1)*(3*unitCost L B)

theorem passStage_le (s : Settings m L B q D) (t : K → Task)
    (o : VisitOrder K) (u : VisitIndex o) (a : ∀ i, EvalTree m L D (t i) B)
    (h : ∀ i, Ready m L B q (r+1) D (t i)) :
    passStage m L B t o u ≤ passFactor L B * volume t := by
  have hs : passStage m L B t o u ≤ passReads L B*stageRows m L B t o u +
      (B+1)*(3*((∑ i, (a i).preparation)+(∑ i, (a i).recombination))) := by
    simp only [passStage,stageRows,VisitIndex.cache_eq,cachedTree_eq]
    rw [← rowSum o.unique,← rowSum o.unique,visitAll,← sum_add_distrib,
      mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    obtain ⟨c,hc,he⟩ := (a i).buildTree_spec
    rw [hc]
    exact he.passWork_le le_rfl
  have hx : stageRows m L B t o u ≤ (B+1)*volume t := by
    rw [stageRows_eq o u a,Nat.succ_mul]
    exact (countStage_le s o a).trans (Nat.add_le_add_left
      (by have := familyShrink a s h; omega) _)
  have hg : (∑ i, (a i).preparation)+(∑ i, (a i).recombination) ≤
      unitCost L B*volume t := by
    have := (familyCharges a s h).2
    omega
  exact hs.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hx)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg))).trans_eq (by unfold passFactor; ring))

def passPlan (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → ℕ
  | 0, _, _, _, _, _, _ => 0
  | r+1, _, _, _, t, o, u =>
    passStage m L B t o u +
      match indexedLevel m L B k q t o u u.labels with
      | none => 0
      | some z => passPlan m L B k q r z.1.next.task z.1.next.order z.2

theorem passPlan_le (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    passPlan m L B k q r t o u ≤ 2*passFactor L B * volume t := by
  induction r generalizing K with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨a,W,P,A,hl,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at hl
    rw [passPlan,mul_assoc,two_mul]
    apply Nat.add_le_add (passStage_le s t o u a h)
    split
    · exact Nat.zero_le _
    rename_i z hz
    have he := (indexedLevel_eq m L B k q t o u).trans hl
    rw [hz,Option.map_some] at he
    rcases z with ⟨c,v⟩
    obtain rfl : c = checkedLevel a o W P A := Option.some.inj he
    have hi := ih _ (nextOrder a o) v (familyReady a h)
    rw [mul_comm 2,mul_assoc] at hi
    exact hi.trans (Nat.mul_le_mul_left _ (familyShrink a s h))

end QLDPCEncoding.AdditiveFFT
