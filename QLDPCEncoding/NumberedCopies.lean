import QLDPCEncoding.NumberedAdder

namespace QLDPCEncoding.RowMap
open Finset TailEvaluation

variable {I : Type} [DecidableEq I] {n : ℕ} (order : Fin n ≃ I) (q : ℕ)

private def onlyEmpty (I : Type) :
    I × ↥({∅} : Finset (Finset (Fin q))) ≃ I :=
  ⟨Prod.fst, fun i => (i,⟨∅,by simp⟩), by
    rintro ⟨i,t,ht⟩
    have : t = ∅ := mem_singleton.mp ht
    subst t
    rfl, fun _ => rfl⟩

def numberedCopies : CleanAddition (fan I (Fin q)) (I × Empty) := by
  let D : Finset (Finset (Fin q)) := {∅}
  let e := onlyEmpty q I
  let f := Equiv.refl (I × Finset (Fin q))
  have h : (LinearEquiv.funCongrLeft Bit Bit f.symm).toLinearMap.comp
      ((CleanAddition.fiberMap I (evaluation D)).comp
        (LinearEquiv.funCongrLeft Bit Bit e).toLinearMap) = fan I (Fin q) := by
    apply LinearMap.ext
    intro x
    funext p
    change (∑ t ∈ p.2.powerset, pad D (fun _ => x p.1) t) = x p.1
    rw [sum_eq_single ∅]
    · simp [pad,D]
    · intro t _ ht
      simp [pad,D,ht]
    · simp
  let A := ((numberedAdder D).parallelOn _ ((List.nodup_finRange n).map order.injective)
    (fun i => List.mem_map.mpr ⟨order.symm i,List.mem_finRange _,order.apply_symm_apply _⟩)).reindex e f
  exact ⟨A.layers,A.valid,fun x y => by rw [← h]; exact A.run x y⟩

theorem numberedCopies_cost :
    (numberedCopies order q).layers.length = 2*q+1 ∧
    (numberedCopies order q).layers.flatten.length ≤ copyCost n q := by
  unfold numberedCopies
  let D : Finset (Finset (Fin q)) := {∅}
  have hn := (List.nodup_finRange n).map order.injective
  have ha : ∀ i, i ∈ (List.finRange n).map order :=
    fun i => List.mem_map.mpr ⟨order.symm i,List.mem_finRange _,order.apply_symm_apply _⟩
  obtain ⟨g,d⟩ := ((numberedAdder D).parallelOn _ hn ha).reindex_resources
    (onlyEmpty q I) (Equiv.refl _)
  obtain ⟨gp,dp⟩ := (numberedAdder D).parallelOn_resources _ hn ha
  obtain ⟨hd,hg⟩ := numberedCost D
  rw [gp,List.length_map,List.length_finRange] at g
  rw [dp,hd] at d
  simp only [D,card_singleton] at hg
  exact ⟨d,g.le.trans (Nat.mul_le_mul_left n hg)⟩

end QLDPCEncoding.RowMap
