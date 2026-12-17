import QLDPCEncoding.RowMap
import QLDPCEncoding.Counted
import Mathlib.Algebra.BigOperators.Fin

namespace QLDPCEncoding.RowMap

variable {I J W : Type} {m n p q : ℕ}

/-- Pad a numeric address to a p-bit mask. -/
def slot (i : Fin n ≃ I) (hp : n ≤ 2^p) : I ↪ Finset (Fin p) where
  toFun x := Finset.univ.filter fun j =>
    finFunctionFinEquiv.symm (Fin.castLE hp (i.symm x)) j = (1 : Fin 2)
  inj' := by
    intro x y h
    have hx : finFunctionFinEquiv.symm (Fin.castLE hp (i.symm x)) =
        (finFunctionFinEquiv.symm (Fin.castLE hp (i.symm y)) : Fin p → Fin 2) := by
      funext j
      have hh := Finset.ext_iff.mp h j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hh
      exact (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ hh
    exact i.symm.injective (Fin.ext (congrArg (fun z : Fin (2^p) => z.val) (finFunctionFinEquiv.symm.injective hx)))

variable (i : Fin n ≃ I) (j : Fin m ≃ J)
  (a : I ↪ Finset (Fin p)) (b : J ↪ Finset (Fin q))
  (M : Matrix J I Bit)

def link (u : Fin m × Fin n) : (J × Finset (Fin p)) × (I × Finset (Fin q)) :=
  ((j u.1,a (i u.2)),i u.2,b (j u.1))

/-- Test every matrix entry in row-major order. Only nonzero entries
produce gates. The charge includes the explicit p- and q-bit masks. -/
def orderedLinks : Counted (List ((J × Finset (Fin p)) × (I × Finset (Fin q)))) :=
  let candidates := List.finRange m ×ˢ List.finRange n
  let keep := candidates.filter fun u => decide (M (j u.1) (i u.2) ≠ 0)
  ⟨keep.map (link i j a b),2*candidates.length + keep.length*(p+q+4)⟩

theorem orderedLinks_work :
    (orderedLinks i j a b M).work ≤ 2*(m*n)+(m*n)*(p+q+4) := by
  have hc : (List.finRange m ×ˢ List.finRange n).length = m*n := by
    rw [List.length_product,List.length_finRange,List.length_finRange]
  dsimp only [orderedLinks]
  rw [hc]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  exact (List.length_filter_le _ _).trans_eq hc

variable [Fintype I] [Fintype J]

theorem orderedLinks_perm :
    (orderedLinks i j a b M).value.Perm (links a b M).edges.toList := by
  have hi : Function.Injective (link i j a b) := by
    intro x y h
    exact Prod.ext (j.injective (congrArg (fun p => p.1.1) h))
      (i.injective (congrArg (fun p => p.2.1) h))
  have hn : (orderedLinks i j a b M).value.Nodup :=
    (((List.nodup_finRange m).product (List.nodup_finRange n)).filter _).map hi
  rw [List.perm_ext_iff_of_nodup hn (links a b M).edges.nodup_toList]
  intro z
  simp only [orderedLinks,List.mem_map,List.mem_filter,decide_eq_true_eq,links,
    Finset.mem_toList,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,v⟩,⟨_,hu⟩,rfl⟩
    exact ⟨(j u,i v),hu,rfl⟩
  · rintro ⟨⟨y,x⟩,h,rfl⟩
    exact ⟨(j.symm y,i.symm x),⟨List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
      by simpa using h⟩,by simp [link]; rfl⟩

theorem indexed_link_gates (hp : n ≤ 2^p) (hq : m ≤ 2^q)
    (place : GatePlacement (I × Finset (Fin q)) (J × Finset (Fin p)) W) :
    ((orderedLinks i j (slot i hp) (slot j hq) M).value.map place.gate).Perm
      (place.emit (links (slot i hp) (slot j hq) M)) :=
  (orderedLinks_perm i j _ _ M).map _

end QLDPCEncoding.RowMap

namespace QLDPCEncoding.GatePlacement
variable {I J W : Type} [DecidableEq W]

/-- A fixed enumeration of a matching can replace its abstract edge
order. The control bank is unchanged by every gate in either order. -/
theorem permuted_action (place : GatePlacement I J W)
    {es fs : List (J × I)} (h : es.Perm fs) (x : Bits W) :
    CNOT.run (es.map place.gate) x = CNOT.run (fs.map place.gate) x := by
  induction h generalizing x with
  | nil => rfl
  | cons a h ih => exact ih ((place.gate a).apply x)
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)
  | swap a b l =>
    have he : (place.gate a).apply ((place.gate b).apply x) =
        (place.gate b).apply ((place.gate a).apply x) := by
      funext w
      simp [CNOT.apply,gate,(place.separate a.2 b.1).symm,
        (place.separate b.2 a.1).symm,add_right_comm]
      rfl
    exact congrArg (CNOT.run (l.map place.gate)) he

theorem permuted_matching (place : GatePlacement I J W) (M : Matching I J)
    {es : List (J × I)} (h : es.Perm M.edges.toList) :
    (es.map place.gate).Pairwise CNOT.Disjoint ∧
    (es.map place.gate).length = M.edges.card ∧
    ∀ x, CNOT.run (es.map place.gate) x = CNOT.run (place.emit M) x := by
  have hp : (es.map place.gate).Perm (place.emit M) := h.map _
  have hn := hp.nodup_iff.mpr (place.emit_nodup M)
  refine ⟨?_,hp.length_eq.trans (place.length_emit M),fun x => place.permuted_action h x⟩
  exact List.Pairwise.imp_of_mem (fun ha hb hne =>
    place.emitted_gates_disjoint M (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) hne) hn

end QLDPCEncoding.GatePlacement
