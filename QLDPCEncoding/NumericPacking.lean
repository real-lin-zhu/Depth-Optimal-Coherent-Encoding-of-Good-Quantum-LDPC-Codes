import QLDPCEncoding.IntervalBounds
import QLDPCEncoding.FrontierScan
import QLDPCEncoding.IntegerBatches

namespace QLDPCEncoding.TailEvaluation

theorem scanPacks_map {X Y : Type} (f : X → Y) (w : Y → ℕ) (cap : ℕ) (xs : List X) :
    (scanPacks w cap (xs.map f)).value =
      ((scanPacks (w ∘ f) cap xs).value.1,
        (scanPacks (w ∘ f) cap xs).value.2.map (List.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,scanPacks,ih,scanPacks]
    cases h : (scanPacks (w ∘ f) cap xs).value.2 with
    | nil => rfl
    | cons l ls =>
      by_cases ht : w (f x) + (scanPacks (w ∘ f) cap xs).value.1 ≤ cap <;>
        simp [Function.comp_apply,ht]

end QLDPCEncoding.TailEvaluation

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation

def packCodes (m k q : ℕ) (xs : List TaskCode) :=
  scanPacks (fun x => 2^x.dim) (batchCap m k q) xs

structure ForestPlan where
  intervals : List (List (List TaskCode))
  terminal : List TaskCode
  deriving DecidableEq, Repr

def planIntervals (m L B k q : ℕ) : ℕ → List TaskCode → ForestPlan
  | 0, xs => ⟨[],xs⟩
  | r+1, xs =>
    let next := xs.flatMap fun x => frontierScan m L B x.dim x.cap
    let p := planIntervals m L B k q r next
    ⟨(packCodes m k q xs).value.2 :: p.intervals,p.terminal⟩

def numericPlan (m L B k : ℕ) :=
  planIntervals m L B k (2^m) L
    (List.replicate (2^(3*L)) ⟨m-3*L,k,false⟩)

def ForestPlan.depth (m L B : ℕ) (p : ForestPlan) :=
  p.intervals.foldr (fun bs d => B*(12*(10*L+1)+12) + d +
    bs.length * (2*(B*combineDepth L)+1)) (2*m+1)

def slicedDepth (m L B k : ℕ) :=
  2*(2*(3*L)+1)+(2*(numericPlan m L B k).depth m L B+1)

namespace EvalTree
noncomputable section
variable {m L B k q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]

def packTasks (o : VisitOrder K) (t : K → Task) (m k q : ℕ) :=
  scanPacks (fun i => (t i).volume) (batchCap m k q) o.items

omit [DecidableEq K] in
theorem packTasks_eq (o : VisitOrder K) (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k) (t : K → Task) :
    (packTasks o t m k q).value.2 = batches o t (D/(16*m)*q) := by
  have h : 2*k ≤ m := by
    have : 2*(k:ℝ) ≤ m := by linarith [s.hd]
    exact_mod_cast this
  rw [hk]
  exact (scanPacks_spec _ _ _ _ (batchCap_spec s.hm h)).1

omit [DecidableEq K] in
theorem packCodes_spec (o : VisitOrder K) (s : Settings m L B q D)
    (hk : D = (m:ℝ)/2-k) (t : K → Task) :
    (packCodes m k q (o.items.map (codeOf t))).value.2 =
      (batches o t (D/(16*m)*q)).map (List.map (codeOf t)) ∧
    (packCodes m k q (o.items.map (codeOf t))).work = (packTasks o t m k q).work := by
  rw [← packTasks_eq o s hk]
  constructor
  · rw [packCodes,scanPacks_map]
    rfl
  · rw [packCodes,packTasks,scanPacks_work,scanPacks_work,List.length_map]

end
end EvalTree
end QLDPCEncoding.AdditiveFFT
