import QLDPCEncoding.PrefixStore
import QLDPCEncoding.PrefixVisits

namespace QLDPCEncoding.AdditiveFFT
open EvalTree TailEvaluation VisitIndex Finset

def tableRate (w : ℕ) := w*(4*w+12)

/-- An empty directory has no possible requests and needs no allocation. -/
def tableCost {K : Type} {V : K → Type} (p : ∀ i, VisitOrder (V i)) (w : ℕ)
    (is : List K) :=
  let r := offsets p w is (digits w 0)
  r.work + if is.isEmpty then 0 else
    (storeColumns w w r.value).work + (labelRows w is.length).work + is.length*(w+1)

theorem tableCost_le {K : Type} {V : K → Type} {p : ∀ i, VisitOrder (V i)}
    (b : ∀ i, VisitIndex (p i)) (is : List K) {w : ℕ} (hw : 1 ≤ w) :
    tableCost p w is ≤ ((is.map fun i => (p i).items.length).sum*5+is.length*4)*tableRate w := by
  obtain ⟨he,hc⟩ := offsets_spec b is w 0 hw
  unfold tableCost
  dsimp only
  split
  · rw [add_zero]
    exact hc.trans (Nat.mul_le_mul_left _ (by unfold tableRate; nlinarith))
  · rename_i h
    have hl : 1 ≤ is.length := by cases is <;> simp_all
    rw [storeColumns_work,he,List.length_map,directory_length]
    let n := (is.map fun i => (p i).items.length).sum
    change _ ≤ (n*5+is.length*4)*tableRate w
    unfold tableRate
    apply (Nat.add_le_add_right hc _).trans
    change (n*5+is.length*4)*w + _ ≤ _
    nlinarith only [labelRows_work w is.length,hl,Nat.mul_le_mul_left (w*(4*w+7)) hl,
      Nat.mul_le_mul_left w hl,hw,Nat.zero_le (n*w*w),Nat.zero_le (n*w),
      Nat.zero_le (is.length*w*w)]

def CompiledTree.offsetCost (w : ℕ) : {t : Task} → CompiledTree t → ℕ
  | _, .leaf _ => 0
  | _, .split s cs =>
    tableCost (fun i => (cs i).frontier.order) w s.visit.items +
      (s.visit.items.map fun i => offsetCost w (cs i)).sum

variable {K : Type} [DecidableEq K] {t : K → Task} {w : ℕ}

def familyOffsetCost (w : ℕ) (o : VisitOrder K) (cs : ∀ i, CompiledTree (t i)) :=
  tableCost (fun i => (cs i).frontier.order) w o.items +
    (o.items.map fun i => (cs i).offsetCost w).sum

omit [DecidableEq K] in
theorem familyOffsetCost_le (hw : 1 ≤ w) (o : VisitOrder K) (cs : ∀ i, CompiledTree (t i))
    (h : ∀ i, (cs i).offsetCost w + ((cs i).frontier.order.items.length*5+4)*tableRate w ≤
      ((cs i).prefixVisits*5+(cs i).cacheRows*4)*tableRate w) :
    familyOffsetCost w o cs ≤ ((o.items.map fun i => (cs i).prefixVisits).sum*5 +
      (o.items.map fun i => (cs i).cacheRows).sum*4)*tableRate w := by
  have hc := tableCost_le (p := fun i => (cs i).frontier.order)
    (fun i => (cs i).visits) o.items hw
  unfold familyOffsetCost
  apply (Nat.add_le_add_right hc _).trans
  clear hc
  induction o.items with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith only [ih,h i]

theorem CompiledTree.offsetCost_le (hw : 1 ≤ w) {x : Task} (c : CompiledTree x) :
    c.offsetCost w + (c.frontier.order.items.length*5+4)*tableRate w ≤
      (c.prefixVisits*5+c.cacheRows*4)*tableRate w := by
  induction c with
  | leaf => change 0 + (1*5+4)*tableRate w ≤ (1*5+1*4)*tableRate w; omega
  | split s cs ih =>
    have hc := familyOffsetCost_le hw s.visit cs ih
    rw [prefixVisits,cacheRows]
    unfold familyOffsetCost at hc
    rw [offsetCost]
    nlinarith only [hc]

def stageOffsetCost (m L B w : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :=
  let cs := u.cache fun i => cachedTree m L B (t i)
  if h : VisitIndex.complete o cs then
    familyOffsetCost w o (fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp h i))
  else 0

theorem stageOffsetCost_le (m L B : ℕ) (hw : 1 ≤ w) (t : K → Task)
    (o : VisitOrder K) (u : VisitIndex o) :
    stageOffsetCost m L B w t o u ≤
      (stagePrefixVisits m L B t o u*5 + stageRows m L B t o u*4)*tableRate w := by
  unfold stageOffsetCost stagePrefixVisits stageRows
  dsimp only
  split
  · rename_i h
    let cs := u.cache fun i => cachedTree m L B (t i)
    let a := fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp h i)
    have he (i : K) : cs i = some (a i) := (Option.some_get _).symm
    apply (familyOffsetCost_le hw o a (fun i => (a i).offsetCost_le hw)).trans
    change _ ≤ ((o.items.map fun i => ((cs i).map CompiledTree.prefixVisits).getD 0).sum*5 +
      (o.items.map fun i => ((cs i).map CompiledTree.cacheRows).getD 0).sum*4)*tableRate w
    simp only [he,Option.map_some,Option.getD_some,le_refl]
  · exact Nat.zero_le _

end QLDPCEncoding.AdditiveFFT
