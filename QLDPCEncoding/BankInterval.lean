import QLDPCEncoding.BankBatch

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation

variable {m L q depth : ℕ} {D : ℝ} {K : Type} [DecidableEq K]
  {t : K → Task} {n : K → ℕ} (trees : ∀ i, EvalTree m L D (t i) (n i))

inductive BankPlan (depth : ℕ) : List (List K) → Type 1
  | nil : BankPlan depth []
  | cons {l ls} : BankBatch trees l depth → BankPlan depth ls → BankPlan depth (l::ls)

variable {b : ℕ} (key : K ↪ ℕ) (num : BatchMemory trees → Fin b)

def BankPlan.run (w : ℕ) : {bs : List (List K)} → BankPlan trees depth bs →
    Counted (Option (List (ℕ × ℕ)))
  | _,.nil => pure (some [])
  | _,.cons a rest => do
    let x ← BankBatch.run trees key num a w
    let y ← run w rest
    pure (Option.map₂ (· ++ ·) x y)

def bankSize (q depth rows gates batches : ℕ) :=
  rows+4*gates+batches*(3*q+2*depth+2)

theorem bankTrace {bs : List (List K)} {layers}
    (h : TableStep.Trace (rowPlacement trees q depth) bs layers)
    (w size : ℕ) (hs : bankSize q depth bs.flatten.length layers.flatten.length bs.length ≤ size) :
    ∃ plan : BankPlan trees depth bs,
      (BankPlan.run trees key num w plan).value = some (layers.flatten.map (ends (addr num))) ∧
      (BankPlan.run trees key num w plan).work ≤
        bankSize q depth bs.flatten.length layers.flatten.length bs.length * bankRate w size := by
  induction h with
  | nil => exact ⟨.nil,rfl,Nat.zero_le _⟩
  | @cons l ls p layers hl _ ih =>
    have ht : bankSize q depth (l::ls).flatten.length
        (p.program.layers ++ layers).flatten.length (l::ls).length =
        bankUnits q depth l.length p.program.gates +
          bankSize q depth ls.flatten.length layers.flatten.length ls.length := by
      simp only [bankSize,bankUnits,List.flatten_cons,List.flatten_append,List.length_append,
        List.length_cons,Nat.succ_mul ls.length]
      change _ = l.length+4*p.program.layers.flatten.length+_+_+_+_
      omega
    rw [ht] at hs
    obtain ⟨a,ha,ca⟩ := bankBatch_spec trees key num hl w size (by omega)
    obtain ⟨rest,hr,cr⟩ := ih (by omega)
    refine ⟨.cons a rest,?_,?_⟩
    · simp only [BankPlan.run,Counted.bind_value,Counted.pure_value,ha,hr,
        List.flatten_append,List.map_append]
      rfl
    · rw [ht,Nat.add_mul]
      simp only [BankPlan.run,Counted.bind_work,Counted.pure_work,add_zero]
      exact Nat.add_le_add ca cr

theorem bankInterval {bs : List (List K)} {A : CleanAddition (batchMap trees) (Fin (3*q))}
    (h : IntervalPlacement trees q depth bs A) (w : ℕ) :
    let size := bankSize q depth bs.flatten.length A.layers.flatten.length bs.length
    let f := addr (n := 3*q) num ∘ (Equiv.sumAssoc (Sources trees) (FamilyOut t) (Fin (3*q))).symm
    ∃ plan : BankPlan trees depth bs,
      (BankPlan.run trees key num w plan).value = some (A.layers.flatten.map (ends f)) ∧
      (BankPlan.run trees key num w plan).work ≤ size * bankRate w size := by
  obtain ⟨layers,ht,ha⟩ := h
  obtain ⟨plan,hv,hc⟩ := bankTrace trees key num ht w _ le_rfl
  refine ⟨plan,hv.trans ?_,?_⟩
  · rw [ha,CNOT.flatten_embedLayers,List.map_map]
    congr 2
    funext g
    simp [ends,Function.comp_def,CNOT.embed]
  · simpa only [ha,CNOT.flatten_embedLayers,List.length_map] using hc

end QLDPCEncoding.AdditiveFFT.EvalTree
