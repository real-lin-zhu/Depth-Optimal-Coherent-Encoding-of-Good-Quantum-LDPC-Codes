import QLDPCEncoding.WeaveStage

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open EvalTree

variable {K : Type} [Fintype K] [DecidableEq K] (m L B k q : ℕ)
    (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)

def fromTrees (cs : ∀ i, Option (Counted (CompiledTree (t i)))) :
    Option (Counted (Σ c : LevelCode t q, VisitIndex c.next.order)) :=
  if h : VisitIndex.complete o cs then
    let trees := fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp h i)
    let W := fun i => (trees i).value
    let bs := (packTasks o t m k q).value.2
    let z := stage o u W L B (bankWidth m)
    (finishInterval W z.value.2 q (B*combineDepth L) bs).map fun post =>
      ⟨⟨⟨Bank.indexed u.labels (fun i => (W i).preBank),z.value.1,
         CompiledFrontier.join o (fun i => (W i).frontier),post⟩,
        u.join (p := fun i => (W i).frontier.order) fun i => (W i).visits⟩,z.work+(o.items.map fun i => (trees i).work).sum⟩
  else none

/-- Merge the degree classes inside each cached tree, then interleave
and link the two passes. The bank plan charges restoration. -/
def level := fromTrees m L B k q t o u (u.cache fun i => mergedTree (bankWidth m) m L B (t i))

theorem level_spec (hm : 4 ≤ m) (hl : L ≤ m) (hb : 1 ≤ B) (hB : B ≤ m)
    (hlow : 1 ≤ L) (hd : ∀ i, (t i).dim ≤ m) {D : ℝ} (a : ∀ i, EvalTree m L D (t i) B)
    {z} (hz : indexedLevel m L B k q t o u u.labels = some z) :
    ∃ c, level m L B k q t o u = some ⟨z,c⟩ ∧
      c ≤ m^39+passStage m L B t o u*m^39 := by
  unfold indexedLevel assembleIndexedLevel at hz
  dsimp only at hz
  split at hz
  next ok =>
    let cs := u.cache fun i => cachedTree m L B (t i)
    let W := fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp ok i)
    have he : passStage m L B t o u =
        (o.items.map fun i => (W i).passWork L B B).sum := by
      simp only [passStage]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      change ((cs i).map _).getD 0 = _
      rw [show cs i = some (W i) from (Option.some_get _).symm]
      rfl
    have htree (i : K) : buildTree m L B (t i) = some (W i) := by
      have h : cs i = some (W i) := (Option.some_get _).symm
      unfold cs at h
      rw [u.cache_eq,cachedTree_eq] at h
      exact h
    have hfits (i : K) : fits (bankWidth m) (W i) := by
      obtain ⟨c,hc,hmatches⟩ := (a i).buildTree_spec
      rw [htree] at hc
      cases hc
      exact fits_spec hmatches ((hd i).trans (show m ≤ bankWidth m by
        unfold bankWidth
        exact (Nat.le_succ m).trans (Nat.le_self_pow (by decide) _)))
    choose cost eq bound using fun i => mergedTree_spec (bankWidth m) hlow (htree i) (hfits i)
    have hv := (u.cache_eq (fun i => mergedTree (bankWidth m) m L B (t i))).trans (funext eq)
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [level,hv,fromTrees,dif_pos ((VisitIndex.complete_iff _ _).mpr (fun _ => rfl))]
    dsimp only
    erw [stage_eq o u W L B (bankWidth m),ha]
    rw [he]
    exact ⟨_,rfl,stage_budget o u W L B hm hl hb hB cost bound⟩
  · contradiction

def plan (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → Option ℕ
  | 0, _, _, _, _, _, _ => some 0
  | r+1, _, _, _, t, o, u =>
    match level m L B k q t o u with
    | none => none
    | some ⟨z,c⟩ => (plan m L B k q r z.1.next.task z.1.next.order z.2).map (c+·)

variable {m L B k q : ℕ} {D : ℝ}
theorem plan_spec (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (hm : 4 ≤ m) (hB : B ≤ m)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (h : ∀ i, Ready m L B q r D (t i)) :
    ∃ c, plan m L B k q r t o u = some c ∧
      c ≤ r*m^39 + passPlan m L B k q r t o u*m^39 := by
  induction r generalizing K with
  | zero => exact ⟨0,rfl,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨a,W,P,A,ha,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at ha
    have he := (indexedLevel_eq m L B k q t o u).trans ha
    obtain ⟨⟨c,v⟩,hc,hv⟩ := Option.map_eq_some_iff.mp he
    change c = checkedLevel a o W P A at hv
    subst c
    obtain ⟨p,ep,bp⟩ := ih _ (nextOrder a o) v (familyReady a h)
    obtain ⟨d,ed,bd⟩ := level_spec m L B k q t o u hm s.hL (positiveB s) hB
      (by have := s.hl; omega) (fun i => (h i).1) a hc
    rw [plan,passPlan,hc,ed]
    change ∃ c, (plan m L B k q r _ (nextOrder a o) v).map (d+·) = some c ∧
      c ≤ (r+1)*m^39 + (passStage m L B t o u+
        passPlan m L B k q r _ (nextOrder a o) v)*m^39
    erw [ep,Nat.succ_mul r,add_mul (passStage ..)]
    exact ⟨d+p,rfl,(Nat.add_le_add bd bp).trans_eq (by rw [add_add_add_comm,add_comm (m^39)]; rfl)⟩

end QLDPCEncoding.AdditiveFFT.LayerStream
