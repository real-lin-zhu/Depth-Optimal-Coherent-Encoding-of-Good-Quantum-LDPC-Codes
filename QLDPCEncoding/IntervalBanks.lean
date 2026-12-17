import QLDPCEncoding.BankScale
import QLDPCEncoding.LevelCode

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation Finset
noncomputable section

variable {m L B k r b : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]
    {t : K → Task} (trees : ∀ i, EvalTree m L D (t i) B)

theorem intervalBanks (s : Settings m L B (2^m) D) (hk : D = (m:ℝ)/2-k)
    (hm : 4 ≤ m) (hb : B ≤ m) (o : VisitOrder K)
    (h : ∀ i, Ready m L B (2^m) (r+1) D (t i)) (hv : volume t ≤ 2^m)
    (key : K ↪ ℕ) (num : BatchMemory trees → Fin b) :
    let bs := (packTasks o t m k (2^m)).value.2
    let d := B*combineDepth L
    let f := addr (n := 3*2^m) num ∘
      (Equiv.sumAssoc (Sources trees) (FamilyOut t) (Fin (3*2^m))).symm
    ∃ (A : CleanAddition (batchMap trees) (Fin (3*2^m))) (plan : BankPlan trees d bs),
      compileInterval m L t (fun _ => B) (2^m) d bs = some ⟨Sources trees,A.layers⟩ ∧
      (BankPlan.run trees key num (bankWidth m) plan).value =
        some (A.layers.flatten.map (ends f)) ∧
      (BankPlan.run trees key num (bankWidth m) plan).work ≤ 2^m*m^30 := by
  rw [packTasks_eq o s hk]
  let bs := batches o t (D/(16*m)*((2^m:ℕ):ℝ))
  obtain ⟨A,ga,_,ha⟩ := packed trees o s.pos (fun i => (h i).2.2.2)
    (B := B) (fun _ => le_rfl)
  obtain ⟨plan,he,hw⟩ := bankInterval trees key num ha (bankWidth m)
  refine ⟨A,plan,IntervalPlacement.compiled trees ha,he,hw.trans (bankBudget_scale hm ?_)⟩
  apply bankSize_le hm s.hL hb Nat.one_le_two_pow
  · have hf : bs.flatten = o.items := TailEvaluation.pack_flatten _ _ _
    change bs.flatten.length ≤ _
    rw [hf,visitLength]
    apply le_trans _ hv
    calc
      _ = ∑ _i : K, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_two_pow
  · rw [ga]
    exact ((Nat.le_add_left _ _).trans (familyCharges trees s h).2).trans
      (Nat.mul_le_mul_left _ hv)
  · exact (packedCount o s (fun i => (h i).2.2.2)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _)

end
end QLDPCEncoding.AdditiveFFT.EvalTree
