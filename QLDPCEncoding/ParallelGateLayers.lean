import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

/-!
# Combine schedules on disjoint wires

Matching time slots can be joined while preserving the order within
each schedule. If every pair of gates from the two schedules commutes,
the product operator equals that of the two schedules in sequence.
-/

namespace QLDPCEncoding

variable {Gate : Type}

def mergeGateLayers : List (List Gate) → List (List Gate) → List (List Gate)
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a ++ b) :: mergeGateLayers as bs

theorem mergeGateLayers_depth (a b : List (List Gate)) :
    (mergeGateLayers a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [mergeGateLayers]
  | cons layer a ih => cases b <;> simp [mergeGateLayers, ih, max_def] <;> omega

theorem mergeGateLayers_size (a b : List (List Gate)) :
    (mergeGateLayers a b).flatten.length = a.flatten.length + b.flatten.length := by
  induction a generalizing b with
  | nil => simp [mergeGateLayers]
  | cons layer a ih =>
    cases b with
    | nil => simp [mergeGateLayers]
    | cons next b =>
      simp only [mergeGateLayers, List.flatten_cons, List.length_append, ih]
      omega

theorem mem_mergeGateLayers (a b : List (List Gate)) (u : Gate) :
    u ∈ (mergeGateLayers a b).flatten ↔ u ∈ a.flatten ∨ u ∈ b.flatten := by
  induction a generalizing b with
  | nil => simp [mergeGateLayers]
  | cons layer a ih =>
    cases b with
    | nil => simp [mergeGateLayers]
    | cons next b =>
      simp only [mergeGateLayers, List.flatten_cons, List.mem_append, ih]
      tauto

theorem mergeGateLayers_valid (R : Gate → Gate → Prop) (a b : List (List Gate))
    (ha : ∀ l ∈ a, l.Pairwise R) (hb : ∀ l ∈ b, l.Pairwise R)
    (hm : ∀ x ∈ a.flatten, ∀ y ∈ b.flatten, R x y) :
    ∀ l ∈ mergeGateLayers a b, l.Pairwise R := by
  induction a generalizing b with
  | nil => exact hb
  | cons layer a ih =>
    cases b with
    | nil => exact ha
    | cons next b =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [List.pairwise_append]
        refine ⟨ha _ (List.mem_cons_self ..), hb _ (List.mem_cons_self ..), ?_⟩
        intro x hx y hy
        exact hm _ (List.mem_append_left _ hx) _ (List.mem_append_left _ hy)
      · exact ih b (fun t ht => ha t (List.mem_cons_of_mem _ ht)) (fun t ht => hb t (List.mem_cons_of_mem _ ht))
          (fun x hx y hy => hm x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)) l hl

section Product

variable {M : Type} [Monoid M] (op : Gate → M)

private theorem commute_mapped_products (a b : List Gate) (h : ∀ x ∈ a, ∀ y ∈ b, Commute (op x) (op y)) :
    Commute (a.map op).prod (b.map op).prod := by
  apply Commute.list_prod_left
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact h s hs t ht

theorem mergeGateLayers_product (a b : List (List Gate))
    (h : ∀ x ∈ a.flatten, ∀ y ∈ b.flatten, Commute (op x) (op y)) :
    ((mergeGateLayers a b).flatten.map op).prod = (a.flatten.map op).prod * (b.flatten.map op).prod := by
  induction a generalizing b with
  | nil => simp [mergeGateLayers]
  | cons layer a ih =>
    cases b with
    | nil => simp [mergeGateLayers]
    | cons next b =>
      have hp := ih b (fun x hx y hy => h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
      have hc := commute_mapped_products op next a.flatten (fun y hy x hx =>
        (h x (List.mem_append_right _ hx) y (List.mem_append_left _ hy)).symm)
      simp only [mergeGateLayers, List.flatten_cons, List.map_append, List.prod_append, hp]
      calc
        _ = (layer.map op).prod * ((next.map op).prod * (a.flatten.map op).prod) * (b.flatten.map op).prod := by
          simp only [mul_assoc]
        _ = _ := by rw [hc.eq]; simp only [mul_assoc]

end Product

end QLDPCEncoding
