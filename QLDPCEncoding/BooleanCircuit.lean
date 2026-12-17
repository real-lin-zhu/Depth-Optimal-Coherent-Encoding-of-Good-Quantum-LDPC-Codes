import QLDPCEncoding.TailEvaluation
import QLDPCEncoding.BorrowedReadout

namespace QLDPCEncoding.TailEvaluation
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Half (i : I) := {s : Finset I // i ∉ s}

def position (i : I) : GatePlacement (Half i) (Half i) (Finset I) where
  control := ⟨Subtype.val,Subtype.val_injective⟩
  target := ⟨fun s => insert i s.val, by
    intro a b h
    apply Subtype.ext
    simpa [a.property,b.property] using congrArg (fun t : Finset I => t.erase i) h⟩
  separate a b h := a.property (by change a.val = insert i b.val at h; rw [h]; exact mem_insert_self _ _)

def stage (i : I) := (position i).emit (BorrowedReadout.copy (Half i))

theorem stageRun (i : I) (v : Bits (Finset I)) (s : Finset I) :
    CNOT.run (stage i) v s = if i ∈ s then v s + v (s.erase i) else v s := by
  split
  · rename_i h
    let a : Half i := ⟨s.erase i,notMem_erase _ _⟩
    have ha : (position i).target a = s := insert_erase h
    have he := (position i).run_emit_target (BorrowedReadout.copy (Half i)) v a
    rw [ha,BorrowedReadout.copy,Matching.linear_ofEquiv] at he
    exact he
  · rename_i h
    exact (position i).run_emit_off_target _ _ _ (fun t e => h (e ▸ mem_insert_self i t.val))

omit [Fintype I] in
private theorem splitSum (u : Finset I) (i : I) (hi : i ∉ u) (f : Finset I → Bit) :
    (∑ t ∈ (insert i u).powerset, f t) =
      (∑ t ∈ u.powerset, f t) + ∑ t ∈ u.powerset, f (insert i t) := by
  have hn (t : Finset I) (ht : t ∈ u.powerset) : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  rw [powerset_insert,sum_union, sum_image]
  · intro a ha b hb h
    simpa [hn _ ha,hn _ hb] using congrArg (fun t : Finset I => t.erase i) h
  · apply disjoint_left.mpr
    intro t ht hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact hn _ ht (mem_insert_self _ _)

def layers (l : List I) := l.reverse.map stage

theorem partialRun (l : List I) (hl : l.Nodup) (v : Bits (Finset I)) (s : Finset I) :
    CNOT.run (layers l).flatten v s = ∑ t ∈ (s ∩ l.toFinset).powerset, v (s \ t) := by
  induction l generalizing s with
  | nil => simp [layers,CNOT.run]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have he : layers (i::l) = layers l ++ [stage i] := by simp [layers]
    rw [he,List.flatten_append,List.flatten_singleton,CNOT.run_append,stageRun,ih hn,
      ih hn,List.toFinset_cons]
    split
    · rename_i h
      have h₁ : s ∩ insert i l.toFinset = insert i (s ∩ l.toFinset) := by
        ext j; by_cases e : j = i <;> simp [e,h]
      have h₂ : s.erase i ∩ l.toFinset = s ∩ l.toFinset := by
        ext j; by_cases e : j = i <;> simp [e,hi]
      rw [h₁,h₂,splitSum _ _ (by simp [hi])]
      congr 1
      apply sum_congr rfl
      intro t _
      congr 1
      ext; simp; tauto
    · rename_i h
      have heq : s ∩ insert i l.toFinset = s ∩ l.toFinset := by
        ext j; by_cases e : j = i <;> simp [e,h]
      rw [heq]

def full (I : Type) [Fintype I] [DecidableEq I] := layers (univ : Finset I).toList

theorem fullRun (v : Bits (Finset I)) (s : Finset I) :
    CNOT.run (full I).flatten v s = ∑ t ∈ s.powerset, v t := by
  unfold full
  rw [partialRun _ (nodup_toList _),toList_toFinset,inter_univ]
  apply sum_bij' (fun t _ => s \ t) (fun t _ => s \ t)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ _ => rfl

variable (D : Finset (Finset I))

def pad (x : Bits D) (t : Finset I) : Bit := if h : t ∈ D then x ⟨t,h⟩ else 0

def evaluation : Bits D →ₗ[Bit] Bits (Finset I) where
  toFun x s := ∑ t ∈ s.powerset, pad D x t
  map_add' x y := by
    funext s
    rw [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    unfold pad
    split <;> simp
  map_smul' r x := by
    funext s
    simp only [RingHom.id_apply,Pi.smul_apply,smul_sum]
    apply sum_congr rfl
    intro t _
    unfold pad
    split <;> simp

def put : GatePlacement D D (D ⊕ Finset I) where
  control := ⟨Sum.inl,Sum.inl_injective⟩
  target := ⟨fun s => .inr s.val,fun _ _ h => Subtype.ext (Sum.inr.inj h)⟩
  separate _ _ := Sum.inl_ne_inr

omit [Fintype I] in
theorem putRun (x : Bits D) (y : Bits (Finset I)) :
    CNOT.run ((put D).emit (BorrowedReadout.copy D)) (Sum.elim x y) =
      Sum.elim x (y + pad D x) := by
  funext t
  cases t with
  | inl i => exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  | inr s =>
    by_cases h : s ∈ D
    · have he := (put D).run_emit_target (BorrowedReadout.copy D) (Sum.elim x y) ⟨s,h⟩
      rw [BorrowedReadout.copy,Matching.linear_ofEquiv] at he
      simp only [Sum.elim_inr,Pi.add_apply,pad,dif_pos h]
      exact he
    · rw [GatePlacement.run_emit_off_target _ _ _ _ (by
        intro t e; have he : t.val = s := Sum.inr.inj e; exact h (he ▸ t.property))]
      simp [pad,h]

def output : Finset I ↪ D ⊕ Finset I := ⟨Sum.inr,Sum.inr_injective⟩

omit [Fintype I] in
theorem onOutput (L : List (List (CNOT (Finset I)))) (x : Bits D) (y : Bits (Finset I)) :
    CNOT.run (CNOT.embedLayers (output D) L).flatten (Sum.elim x y) =
      Sum.elim x (CNOT.run L.flatten y) := by
  rw [CNOT.flatten_embedLayers]
  funext t
  cases t with
  | inl i => apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  | inr s => exact congrFun (CNOT.run_embed (output D) L.flatten (Sum.elim x y)) s

end
end QLDPCEncoding.TailEvaluation
