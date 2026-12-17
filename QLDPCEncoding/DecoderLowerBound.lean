import QLDPCEncoding.Algebra
import QEC.Coding.CodeReduction.Classical.Distance
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Log

namespace QLDPCEncoding.DecoderLowerBound

open Finset QEC.Coding QEC.Coding.ClassicalWeightReduction

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I]

private def monomial (s : Finset I) : Bits I → Bit :=
  fun x => ∏ i ∈ s, x i

private def degreeLE (n : ℕ) : Submodule Bit (Bits I → Bit) :=
  Submodule.span Bit {f | ∃ s : Finset I, s.card ≤ n ∧ f = monomial s}

omit [Fintype I] [DecidableEq I] in
private theorem degree_mono {n m : ℕ} (h : n ≤ m) :
    (degreeLE n : Submodule Bit (Bits I → Bit)) ≤ degreeLE m :=
  Submodule.span_mono fun _ ⟨s, hs, e⟩ => ⟨s, hs.trans h, e⟩

omit [Fintype I] [DecidableEq I] in
private theorem monomial_degree (s : Finset I) {n : ℕ} (hs : s.card ≤ n) :
    monomial s ∈ degreeLE n :=
  Submodule.subset_span ⟨s, hs, rfl⟩

omit [Fintype I] [DecidableEq I] in
private theorem constant_degree (a : Bit) (n : ℕ) :
    (fun _ : Bits I => a) ∈ degreeLE n := by
  simpa [monomial, Pi.smul_def] using
    (degreeLE n).smul_mem a (monomial_degree (∅ : Finset I) (Nat.zero_le n))

omit [Fintype I] in
private theorem monomial_mul (s t : Finset I) :
    monomial s * monomial t = monomial (s ∪ t) := by
  funext x
  simp only [Pi.mul_apply, monomial]
  rw [← Finset.prod_union_inter]
  have h : (∏ i ∈ s ∪ t, x i) * (∏ i ∈ s ∩ t, x i) = ∏ i ∈ s ∪ t, x i := by
    calc
      _ = (∏ i ∈ (s ∪ t) \ (s ∩ t), x i) *
          ((∏ i ∈ s ∩ t, x i) * (∏ i ∈ s ∩ t, x i)) := by
        rw [← mul_assoc, prod_sdiff (inter_subset_union : s ∩ t ⊆ s ∪ t)]
      _ = _ := by
        rw [show ∀ z : Bit, z * z = z by decide,
          prod_sdiff (inter_subset_union : s ∩ t ⊆ s ∪ t)]
  exact h

omit [Fintype I] in
private theorem mul_degree {n m : ℕ} {f g : Bits I → Bit}
    (hf : f ∈ degreeLE n) (hg : g ∈ degreeLE m) : f * g ∈ degreeLE (n + m) := by
  change f ∈ Submodule.span Bit _ at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    change g ∈ Submodule.span Bit _ at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht, rfl⟩ := hg
      rw [monomial_mul]
      exact monomial_degree _ ((card_union_le s t).trans (Nat.add_le_add hs ht))
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul a g _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul a f _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

private theorem linear_degree (l : Bits I →ₗ[Bit] Bit) :
    (fun x => l x) ∈ degreeLE 1 := by
  classical
  have h (x : Bits I) : x = ∑ i, x i • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  have e : (fun x => l x) = ∑ i : I, l (Pi.single i 1) • monomial {i} := by
    funext x
    rw [congrArg l (h x), map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp [monomial, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (monomial_degree {i} (by simp))

private def point (s : Finset I) : Bits I := fun i => if i ∈ s then 1 else 0

omit [Fintype I] in
private theorem monomial_point (s t : Finset I) :
    monomial s (point t) = if s ⊆ t then 1 else 0 := by
  classical
  split
  · rename_i h
    apply prod_eq_one
    intro i hi
    simp [point, h hi]
  · rename_i h
    obtain ⟨i, hi, hit⟩ := not_subset.mp h
    exact prod_eq_zero hi (by simp [point, hit])

private theorem expansion {n : ℕ} {f : Bits I → Bit} (hf : f ∈ degreeLE n) :
    ∃ c : Finset I → Bit, (∀ s, n < s.card → c s = 0) ∧
      f = ∑ s : Finset I, c s • monomial s := by
  classical
  change f ∈ Submodule.span Bit _ at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    refine ⟨Pi.single s 1, ?_, ?_⟩
    · intro t ht
      simp [show t ≠ s by rintro rfl; omega]
    · simp [Pi.single_apply, ite_smul, Finset.sum_ite_eq']
  | zero => exact ⟨0, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha, rfl⟩ := hf
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨a + b, fun s hs => by simp [ha s hs, hb s hs], by simp [add_smul, sum_add_distrib]⟩
  | smul a f _ hf =>
    obtain ⟨c, hc, rfl⟩ := hf
    exact ⟨a • c, fun s hs => by simp [hc s hs], by simp [smul_sum, smul_smul]⟩

private theorem eq_zero_of_ball {n : ℕ} {f : Bits I → Bit}
    (hf : f ∈ degreeLE n) (hz : ∀ s : Finset I, s.card ≤ n → f (point s) = 0) :
    f = 0 := by
  classical
  obtain ⟨c, hc, rfl⟩ := expansion hf
  have h (t : Finset I) : c t = 0 := by
    induction t using WellFounded.induction (measure Finset.card).wf with
    | h t ih =>
      by_cases ht : t.card ≤ n
      · have e := hz t ht
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_point, mul_ite,
          mul_one, mul_zero] at e
        rw [Finset.sum_eq_single t] at e
        · simpa using e
        · intro s _ hne
          split
          · rename_i hsub
            exact ih s (card_lt_card (ssubset_of_subset_of_ne hsub hne))
          · rfl
        · simp
      · exact hc t (Nat.lt_of_not_ge ht)
  simp [h]

/-- A syndrome-bit query tree. Leaves can return an entire correction vector. -/
inductive QueryTree (A V : Type) where
  | leaf (output : V)
  | query (check : A) (zero one : QueryTree A V)

namespace QueryTree

variable {V : Type}

def depth : QueryTree A V → ℕ
  | .leaf _ => 0
  | .query _ zero one => max zero.depth one.depth + 1

def eval (syndrome : Bits A) : QueryTree A V → V
  | .leaf output => output
  | .query a zero one => if syndrome a = 0 then zero.eval syndrome else one.eval syndrome

private theorem degree_eval (H : Bits I →ₗ[Bit] Bits A) (read : V → Bit)
    (tree : QueryTree A V) :
    (fun e => read (tree.eval (H e))) ∈ degreeLE tree.depth := by
  induction tree with
  | leaf output => exact constant_degree (read output) 0
  | query a zero one hz ho =>
    let test : Bits I → Bit := fun e => H e a
    have ht : test ∈ degreeLE 1 := linear_degree ((LinearMap.proj a).comp H)
    have ht' : (1 + test) ∈ degreeLE 1 := Submodule.add_mem _ (constant_degree 1 1) ht
    let d := max zero.depth one.depth
    have h := Submodule.add_mem (degreeLE (1 + d))
      (mul_degree ht' (degree_mono (le_max_left _ _) hz))
      (mul_degree ht (degree_mono (le_max_right _ _) ho))
    have e : (fun e => read ((query a zero one).eval (H e))) =
        (1 + test) * (fun e => read (zero.eval (H e))) +
          test * (fun e => read (one.eval (H e))) := by
      funext e
      have hb : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
      rcases hb (H e a) with he | he <;> simp [eval, test, he, bit_add_self]
    rw [e, depth]
    simpa [d, Nat.add_comm] using h

end QueryTree

/-- The unfolding of a single output's backward cone in a bounded-fan-in
Boolean circuit. Input sharing is allowed by the circuit before unfolding. -/
inductive Formula (A : Type) (b : ℕ) where
  | input (a : A)
  | constant (value : Bit)
  | gate (arity : ℕ) (bounded : arity ≤ b) (op : Bits (Fin arity) → Bit)
      (children : Fin arity → Formula A b)

namespace Formula

variable {b : ℕ}

def depth : Formula A b → ℕ
  | .input _ | .constant _ => 0
  | .gate _ _ _ children => univ.sup (fun i => (children i).depth) + 1

def eval (syndrome : Bits A) : Formula A b → Bit
  | .input a => syndrome a
  | .constant value => value
  | .gate _ _ op children => op fun i => (children i).eval syndrome

private theorem prod_degree {J : Type} (s : Finset J) (f : J → Bits I → Bit) (d : ℕ)
    (hf : ∀ j ∈ s, f j ∈ degreeLE d) :
    (∏ j ∈ s, f j) ∈ degreeLE (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, zero_mul]
    exact constant_degree 1 0
  | insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, Nat.add_mul, one_mul, add_comm]
    exact mul_degree (hf j (mem_insert_self _ _)) (ih fun k hk => hf k (mem_insert_of_mem hk))

private theorem gate_degree {k d : ℕ} (op : Bits (Fin k) → Bit)
    (f : Fin k → Bits I → Bit) (hf : ∀ j, f j ∈ degreeLE d) :
    (fun e => op (fun j => f j e)) ∈ degreeLE (k * d) := by
  classical
  let literal (v : Bits (Fin k)) (j : Fin k) : Bits I → Bit :=
    if v j = 1 then f j else 1 + f j
  have hl (v : Bits (Fin k)) (j : Fin k) : literal v j ∈ degreeLE d := by
    unfold literal
    split
    · exact hf j
    · exact Submodule.add_mem _ (constant_degree 1 d) (hf j)
  have hex (e : Bits I) (v : Bits (Fin k)) :
      (∏ j, literal v j e) = if v = (fun j => f j e) then 1 else 0 := by
    have hb : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    split
    · rename_i h
      apply prod_eq_one
      intro j _
      have hj := congrFun h j
      rcases hb (f j e) with he | he <;> simp [literal, hj, he]
    · rename_i h
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ j)
      rcases hb (v j) with hv | hv <;> rcases hb (f j e) with he | he
      all_goals simp_all [literal, bit_add_self]
  have e : (fun e => op (fun j => f j e)) =
      ∑ v : Bits (Fin k), op v • ∏ j, literal v j := by
    funext e
    simp [Finset.sum_apply, Finset.prod_apply, hex, mul_ite, Finset.sum_ite_eq']
  rw [e]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (by
    simpa using prod_degree univ (literal v) d (fun j _ => hl v j))

private theorem degree_eval (H : Bits I →ₗ[Bit] Bits A) (hb : 0 < b) (tree : Formula A b) :
    (fun e => tree.eval (H e)) ∈ degreeLE (b ^ tree.depth) := by
  induction tree with
  | input a => exact linear_degree ((LinearMap.proj a).comp H)
  | constant value => exact constant_degree value 1
  | gate k hk op children ih =>
    let d := Finset.univ.sup fun j => (children j).depth
    have h := gate_degree op (fun j e => (children j).eval (H e)) (d := b ^ d)
      (fun j => degree_mono (Nat.pow_le_pow_right hb
        (Finset.le_sup (f := fun j => (children j).depth) (mem_univ j))) (ih j))
    exact degree_mono (by
      change k * b ^ d ≤ b ^ (d + 1)
      rw [pow_succ, mul_comm k]
      exact Nat.mul_le_mul_left _ hk) h

end Formula

variable (H : Bits I →ₗ[Bit] Bits A) (logical : Bits I →ₗ[Bit] Bit)

private theorem degree_obstruction (m : ℕ) (hm : 1 ≤ m)
    (ell : Bits I) (hSyndrome : H ell = 0) (hLogical : logical ell = 1)
    (correction : Bits A → Bit)
    (correct : ∀ e, HammingWeight e ≤ m → correction (H e) = logical e) :
    (fun e => correction (H e)) ∉ degreeLE m := by
  intro hc
  have hp := Submodule.add_mem (degreeLE m) (degree_mono hm (linear_degree logical)) hc
  have hw (s : Finset I) : HammingWeight (point s) = s.card := by
    have he : hammingSupport (point s) = s := by ext i; by_cases h : i ∈ s <;> simp [hammingSupport, point, h]
    change (hammingSupport (point s)).card = s.card
    rw [he]
  have hz := eq_zero_of_ball hp (fun s hs => by
    simp [Pi.add_apply, correct _ (by rw [hw]; exact hs), bit_add_self])
  have h0 : correction 0 = 0 := by simpa using correct 0 (by simp)
  have h := congrFun hz ell
  simp [Pi.add_apply, hSyndrome, hLogical, h0] at h

/-- Proposition 5.2, query bound. The functional annihilates stabilizers when
applied to CSS corrections. It detects a nontrivial logical word of syndrome zero. -/
theorem query_lower_bound {V : Type} (m : ℕ) (hm : 1 ≤ m)
    (ell : Bits I) (hSyndrome : H ell = 0) (hLogical : logical ell = 1)
    (tree : QueryTree A V) (read : V → Bit)
    (correct : ∀ e, HammingWeight e ≤ m → read (tree.eval (H e)) = logical e) :
    m + 1 ≤ tree.depth := by
  by_contra! h
  exact degree_obstruction H logical m hm ell hSyndrome hLogical (fun s => read (tree.eval s)) correct
    (degree_mono (show tree.depth ≤ m by omega) (tree.degree_eval H read))

/-- Proposition 5.2, circuit bound. The circuit outputs the X correction.
The inequality is equivalent to the ceiling logarithm depth bound for b ≥ 2. -/
theorem circuit_lower_bound (m b D : ℕ) (hm : 1 ≤ m) (hb : 2 ≤ b)
    (ell : Bits I) (hSyndrome : H ell = 0) (hLogical : logical ell = 1)
    (outputs : I → Formula A b) (depth : ∀ i, (outputs i).depth ≤ D)
    (correct : ∀ e, HammingWeight e ≤ m →
      logical (fun i => (outputs i).eval (H e)) = logical e) :
    m + 1 ≤ b ^ D := by
  classical
  by_contra! h
  apply degree_obstruction H logical m hm ell hSyndrome hLogical (fun s => logical (fun i => (outputs i).eval s)) correct
  have e : (fun e => logical (fun i => (outputs i).eval (H e))) =
      ∑ i : I, logical (Pi.single i 1) • fun e => (outputs i).eval (H e) := by
    funext e
    let v : Bits I := fun i => (outputs i).eval (H e)
    have hv : v = ∑ i, v i • Pi.single i 1 := by
      funext j
      simp [Pi.single_apply]
    change logical v = _
    rw [congrArg logical hv, map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp [v, mul_comm]
  rw [e]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (degree_mono
    ((Nat.pow_le_pow_right (by omega : 0 < b) (depth i)).trans (by omega))
    ((outputs i).degree_eval H (by omega)))

omit [Fintype I] [DecidableEq I] in
private theorem logical_functional (stabilizers : Submodule Bit (Bits I))
    (ell : Bits I) (hn : ell ∉ stabilizers) :
    ∃ v : Bits I →ₗ[Bit] Bit, v ell = 1 ∧ ∀ x ∈ stabilizers, v x = 0 := by
  obtain ⟨v, hv, hs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hb : ∀ x : Bit, x ≠ 0 → x = 1 := by decide
  refine ⟨v, hb _ hv, fun x hx => ?_⟩
  have he : v x ∈ stabilizers.map v := ⟨x, hx, rfl⟩
  simpa [hs] using he

omit [Fintype I] [DecidableEq I] in
private theorem functional_eq_of_residual (stabilizers : Submodule Bit (Bits I))
    (v : Bits I →ₗ[Bit] Bit) (hv : ∀ x ∈ stabilizers, v x = 0)
    {error correction : Bits I} (h : error + correction ∈ stabilizers) :
    v correction = v error := by
  have he := hv _ h
  rw [map_add] at he
  calc
    v correction = v error + (v error + v correction) := by
      rw [← add_assoc, bit_add_self, zero_add]
    _ = v error := by rw [he, add_zero]

/-- A CSS decoder must make at least m+1 queries on its worst path. For a
promised-domain query algorithm the tree can be truncated at the promised
depth and its other leaves filled with arbitrary corrections. -/
theorem css_query_lower_bound (stabilizers : Submodule Bit (Bits I))
    (ell : Bits I) (hs : H ell = 0) (hn : ell ∉ stabilizers)
    (m : ℕ) (hm : 1 ≤ m) (tree : QueryTree A (Bits I))
    (correct : ∀ e, HammingWeight e ≤ m → e + tree.eval (H e) ∈ stabilizers) :
    m + 1 ≤ tree.depth := by
  obtain ⟨v, hv, hvS⟩ := logical_functional stabilizers ell hn
  exact query_lower_bound H v m hm ell hs hv tree v
    (fun e he => functional_eq_of_residual stabilizers v hvS (correct e he))

/-- A bounded-fan-in CSS decoder needs depth at least the ceiling base-b
logarithm of m+1. In both CSS bounds,
restricting the Pauli promise to pure X errors of ordinary weight at most m
is sufficient. -/
theorem css_circuit_lower_bound (stabilizers : Submodule Bit (Bits I))
    (ell : Bits I) (hs : H ell = 0) (hn : ell ∉ stabilizers)
    (m b D : ℕ) (hm : 1 ≤ m) (hb : 2 ≤ b)
    (outputs : I → Formula A b) (depth : ∀ i, (outputs i).depth ≤ D)
    (correct : ∀ e, HammingWeight e ≤ m →
      e + (fun i => (outputs i).eval (H e)) ∈ stabilizers) :
    Nat.clog b (m + 1) ≤ D := by
  obtain ⟨v, hv, hvS⟩ := logical_functional stabilizers ell hn
  exact Nat.clog_le_of_le_pow (circuit_lower_bound H v m b D hm hb ell hs hv outputs depth
    (fun e he => functional_eq_of_residual stabilizers v hvS (correct e he))
    )

end
end QLDPCEncoding.DecoderLowerBound
