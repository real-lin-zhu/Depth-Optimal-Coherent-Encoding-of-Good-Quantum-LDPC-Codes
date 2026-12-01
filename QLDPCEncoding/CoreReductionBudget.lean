import QLDPCEncoding.CoreCallCircuit

/-!
# Resource bounds for recursive core reductions
-/

namespace QLDPCEncoding

open scoped Classical

noncomputable section

/-- A base circuit or a pair of sparse interfaces around a recursive solve. -/
inductive RecursiveCoreCircuit : Type → Type 1 where
  | terminal {I V : Type} [Fintype V] (solver : XorSignalCircuit I I V) : RecursiveCoreCircuit I
  | reduce {I S T V W : Type} [Fintype V] [Fintype W] (stage : CoreCallCircuit I S T V W)
      (next : RecursiveCoreCircuit T) : RecursiveCoreCircuit I

namespace RecursiveCoreCircuit

def run {I : Type} : RecursiveCoreCircuit I → Bits I → Bits I
  | @terminal _ _ _ solver => solver.outputMap
  | @reduce _ _ _ _ _ _ _ stage next => stage.run next.run

def signals {I : Type} : RecursiveCoreCircuit I → ℕ
  | @terminal _ V _ _ => Fintype.card V
  | @reduce _ _ _ _ _ _ _ stage next => stage.extraSignals + next.signals

def depth {I : Type} : RecursiveCoreCircuit I → ℕ
  | @terminal _ _ _ solver => Finset.univ.sup solver.level
  | @reduce _ _ _ _ _ _ _ stage next => stage.extraDepth + next.depth

def terminalSignals {I : Type} : RecursiveCoreCircuit I → ℕ
  | @terminal _ V _ _ => Fintype.card V
  | @reduce _ _ _ _ _ _ _ _ next => next.terminalSignals

def terminalDepth {I : Type} : RecursiveCoreCircuit I → ℕ
  | @terminal _ _ _ solver => Finset.univ.sup solver.level
  | @reduce _ _ _ _ _ _ _ _ next => next.terminalDepth

def interfaceSignals {I : Type} : RecursiveCoreCircuit I → List ℕ
  | @terminal _ _ _ _ => []
  | @reduce _ _ _ _ _ _ _ stage next => stage.extraSignals :: next.interfaceSignals

def interfaceDepths {I : Type} : RecursiveCoreCircuit I → List ℕ
  | @terminal _ _ _ _ => []
  | @reduce _ _ _ _ _ _ _ stage next => stage.extraDepth :: next.interfaceDepths

theorem signals_eq {I : Type} (C : RecursiveCoreCircuit I) : C.signals = C.terminalSignals + C.interfaceSignals.sum := by
  induction C with
  | terminal solver => simp [signals, terminalSignals, interfaceSignals]
  | reduce stage next ih => simp [signals, terminalSignals, interfaceSignals, ih, add_left_comm]

theorem depth_eq {I : Type} (C : RecursiveCoreCircuit I) : C.depth = C.terminalDepth + C.interfaceDepths.sum := by
  induction C with
  | terminal solver => simp [depth, terminalDepth, interfaceDepths]
  | reduce stage next ih => simp [depth, terminalDepth, interfaceDepths, ih, add_left_comm]

theorem signals_le_sum {I : Type} (C : RecursiveCoreCircuit I) {charges : List ℕ}
    (h : List.Forall₂ (· ≤ ·) C.interfaceSignals charges) :
    C.signals ≤ C.terminalSignals + charges.sum := by
  have hSum {xs ys : List ℕ} (hr : List.Forall₂ (· ≤ ·) xs ys) : xs.sum ≤ ys.sum := by
    induction hr with
    | nil => simp
    | cons hx _ ih => exact Nat.add_le_add hx ih
  rw [signals_eq]
  exact Nat.add_le_add_left (hSum h) _

private theorem clog_two_le_twice_log {n : ℕ} (hn : 2 ≤ n) : Nat.clog 2 n ≤ 2 * Nat.log 2 n := by
  have hlog : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hn)
  have hc : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) n).le
  omega

private theorem product_log_ge_sum (xs : List ℕ) (h : ∀ v ∈ xs, 0 < v) :
    (xs.map (Nat.log 2)).sum ≤ Nat.log 2 xs.prod := by
  have hp : 2 ^ (xs.map (Nat.log 2)).sum ≤ xs.prod := by
    induction xs with
    | nil => decide
    | cons a xs ih =>
      have ha := h a List.mem_cons_self
      have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
      exact Nat.mul_le_mul (Nat.pow_log_le_self 2 ha.ne') ht
  have hPos : 0 < xs.prod := (Nat.pow_pos (by decide : 0 < 2)).trans_le hp
  exact (Nat.le_log_iff_pow_le (by decide) hPos.ne').mpr hp

/-- A bound on the product of layer sparsities controls the total
interface depth when every nontrivial stage has positive sparsity. -/
theorem depth_le_log_product {I : Type} (C : RecursiveCoreCircuit I) {weights : List ℕ}
    (hw : ∀ k ∈ weights, 1 ≤ k)
    (h : List.Forall₂ (fun d k => d ≤ 10 * Nat.clog 2 (k + 1)) C.interfaceDepths weights) :
    C.depth ≤ C.terminalDepth + 20 * Nat.log 2 ((weights.map (· + 1)).prod) := by
  have hSum {ds ks : List ℕ} (hks : ∀ k ∈ ks, 1 ≤ k)
      (hs : List.Forall₂ (fun d k => d ≤ 10 * Nat.clog 2 (k + 1)) ds ks) :
      ds.sum ≤ 20 * (ks.map (fun k => Nat.log 2 (k + 1))).sum := by
    induction hs with
    | nil => simp
    | @cons d k ds ks hd _ ih =>
      have hk := hks k List.mem_cons_self
      have hlog : Nat.clog 2 (k + 1) ≤ 2 * Nat.log 2 (k + 1) := clog_two_le_twice_log (by omega)
      have htop : d ≤ 20 * Nat.log 2 (k + 1) := by omega
      have ht := ih (fun a ha => hks a (List.mem_cons_of_mem _ ha))
      simp only [List.sum_cons, List.map_cons, Nat.mul_add]
      exact Nat.add_le_add htop ht
  have hp := product_log_ge_sum (weights.map (· + 1)) (fun v hv => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.succ_pos _)
  rw [List.map_map] at hp
  rw [depth_eq]
  exact Nat.add_le_add_left ((hSum hw h).trans (Nat.mul_le_mul_left _ hp)) _

end RecursiveCoreCircuit

/-- Charging each interface to the size lost in its reduction gives the
telescoping size bound. -/
theorem sum_core_interface_charges_le (q cost : ℕ → ℕ) (levels C : ℕ) (hq : Antitone q)
    (hcost : ∀ j < levels, cost j ≤ C * (q j - q (j + 1))) :
    (∑ j ∈ Finset.range levels, cost j) ≤ C * (q 0 - q levels) := by
  have hSum (n : ℕ) : (∑ j ∈ Finset.range n, (q j - q (j + 1))) = q 0 - q n := by
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have h₁ := hq (Nat.zero_le j)
      have h₂ : q (j + 1) ≤ q j := hq (Nat.le_succ j)
      omega
  rw [← hSum levels, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => hcost j (Finset.mem_range.mp hj))

end

end QLDPCEncoding
