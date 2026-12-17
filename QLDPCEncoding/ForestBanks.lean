import QLDPCEncoding.PlanStream

namespace QLDPCEncoding.AdditiveFFT
open EvalTree PrefixAllocation

variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q n : ℕ} {D : ℝ}

theorem levelInterval (m L B k q : ℕ) (t : K → Task) (o : VisitOrder K) :
    (compileLevel m L B k q t o).map LevelCode.restore =
      compileInterval m L t (fun _ => B) q (B*combineDepth L) (packTasks o t m k q).value.2 := by
  unfold compileLevel compileInterval
  dsimp only
  split
  · rw [Option.map_map]
    exact congrFun Option.map_id _
  · rfl

def BankStage (m L B k : ℕ) (D : ℝ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o)
    (c : LevelCode t (2^m)) (next : VisitIndex c.next.order) : Prop :=
  ∃ trees : ∀ i, EvalTree m L D (t i) B,
    let bs := (packTasks o t m k (2^m)).value.2
    ∃ v : VisitIndex (nextOrder trees o),
      (⟨c.next,next⟩ : Σ f : CompiledFrontier, VisitIndex f.order) =
        ⟨(nextFamily trees).code (nextOrder trees o),v⟩ ∧
      volume (nextFamily trees).task + volume t ≤ 2^slotWidth m ∧
      let num := boundaryNumber t o u trees v
      let f := addr (n := 3*2^m) num ∘
        (Equiv.sumAssoc (Sources trees) (FamilyOut t) (Fin (3*2^m))).symm
      ∃ (A : CleanAddition (batchMap trees) (Fin (3*2^m)))
        (plan : BankPlan trees (B*combineDepth L) bs),
        (∃ p : BankPaths trees o u v, BankPlan.streamed p plan) ∧
        c.restore = ⟨Sources trees,A.layers⟩ ∧
        (BankPlan.run trees u.labels.code num (bankWidth m) plan).value =
          some (A.layers.flatten.map (ends f)) ∧
        (BankPlan.run trees u.labels.code num (bankWidth m) plan).work * (1+2*m^39+m^21) +
          ((outputOffsets t o (m+1)).work +
          (outputOffsets (nextFamily trees).task (nextOrder trees o) (m+1)).work) +
          ((outputTables t o m).work + (outputTables (nextFamily trees).task (nextOrder trees o) m).work) +
          BankPlan.restoreVisits trees plan * FastLine.NumericRows.recordPrice (bankWidth m) ≤ 2^m*m^70

def accessPlan (m L B k : ℕ) :
    ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → Prop
  | 0, _, _, _, t, _, u => pricedAccess m t u
  | r+1, _, _, _, t, o, u =>
    pricedAccess m t u ∧
    match indexedLevel m L B k (2^m) t o u u.labels with
    | none => False
    | some z => BankStage m L B k ((m:ℝ)/2-k) t o u z.1 z.2 ∧
        accessPlan m L B k r z.1.next.task z.1.next.order z.2

theorem accessPlan_spec (s : Settings m L B (2^m) D) (hk : D = (m:ℝ)/2-k)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) (hb : B ≤ m) (r : ℕ) (t : K → Task)
    (o : VisitOrder K) (u : VisitIndex o) (h : ∀ i, Ready m L B (2^m) r D (t i))
    (hv : volume t ≤ 2^m) (a : VisitIndex.Access u n (rankWidth m)) (hw : n+r*m^28 ≤ m^31) :
    accessPlan m L B k r t o u := by
  induction r generalizing K n with
  | zero => exact pricedAccess_of_bound hm hv (a.increase (by omega))
  | succ r ih =>
    obtain ⟨x,W,P,A,hl',_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k (2^m) t o = some (checkedLevel x o W P A) at hl'
    have he := (indexedLevel_eq m L B k (2^m) t o u).trans hl'
    obtain ⟨⟨c,v⟩,hc,he'⟩ := Option.map_eq_some_iff.mp he
    change c = _ at he'
    subst c
    obtain ⟨b⟩ := accessNext x hm hl s.hL hb a hv v
    rw [accessPlan,hc]
    rw [Nat.succ_mul] at hw

    have hn : volume (nextFamily x).task ≤ 2^m := by have := familyShrink x s h; omega
    have h₁ := pricedAccess_of_bound hm hv (a.increase (extra := m^31) (by omega))
    have h₂ := pricedAccess_of_bound hm hn (b.increase (extra := m^31) (by omega))
    refine ⟨h₁,?_,ih (nextFamily x).task (nextOrder x o) v (familyReady x h) hn b (by omega)⟩
    rw [← hk]
    refine ⟨x,?_⟩
    intro bs
    obtain ⟨p⟩ := queryBoundary_spec x hm h₁ h₂
    refine ⟨v,rfl,boundaryNumber_size t x s h hv,?_⟩
    intro num
    obtain ⟨T,plan,hc',ha,hw'⟩ := intervalBanks x s hk hm hb o h hv u.labels.code num
    rw [← levelInterval,hl',Option.map_some] at hc'
    refine ⟨T,plan,⟨p,streamPlan p s hm hb h hv plan⟩,Option.some.inj hc',ha,?_⟩
    have hr : bs.flatten.length ≤ 2^m := by
      unfold bs
      rw [packTasks_eq o s hk]
      change (batches o t (D/(16*m)*((2^m:ℕ):ℝ))).flatten.length ≤ _
      have he : (batches o t (D/(16*m)*((2^m:ℕ):ℝ))).flatten = o.items :=
        TailEvaluation.pack_flatten _ _ _
      rw [he,visitLength]
      exact (rootsBound t).trans hv
    have hd := restoreBudget x u.labels.code num plan hm hb hr hw'
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hw')
      (boundaryOffsets t o x s h hv hm))
      (Nat.add_le_add (outputTables_le t o hm hv) (outputTables_le _ (nextOrder x o) hm hn))) hd).trans
    rw [mul_assoc,← mul_add,← mul_add,← mul_add,← mul_add]
    apply Nat.mul_le_mul_left
    have hq : 1+2*m^39+m^21 ≤ 3*m^39 := by
      have := Nat.one_le_pow 21 m (by omega)
      have hh := Nat.mul_le_mul_left (m^21) hm
      rw [← pow_succ,show 21+1=22 from rfl] at hh
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 22 ≤ 39)
      omega
    have hz := Nat.mul_le_mul_left (m^30) hq
    rw [mul_left_comm,← pow_add,show 30+39 = 69 from rfl] at hz
    have hp : m^4+(m^5+m^5)+m^56 ≤ m^69 := by
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 4 ≤ 5)
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 5 ≤ 56)
      have hh := Nat.mul_le_mul_left (m^56) hm
      rw [← pow_succ,show 56+1=57 from rfl] at hh
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 57 ≤ 69)
      omega
    rw [pow_succ _ 69]
    have := Nat.mul_le_mul_left (m^69) hm
    omega

end QLDPCEncoding.AdditiveFFT
