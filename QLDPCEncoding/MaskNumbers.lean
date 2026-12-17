import QLDPCEncoding.EvaluationOutput
import QLDPCEncoding.MaskScan

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation
variable {I : Type} [DecidableEq I] {m : ℕ} (e : Fin m ≃ I)

def maskNumber (s : Finset I) := ((WireTag.masks e).encode s).val

omit [DecidableEq I] in
theorem maskNumber_slot (i : Fin (2^m)) :
    maskNumber e (e.finsetCongr (RowMap.slot (Equiv.refl _) (le_refl _) i)) = i.val := by
  let g : Fin m → Fin 2 := finFunctionFinEquiv.symm i
  let f : I ↪ ℕ := e.symm.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  change (∑ j ∈ ((Finset.univ.filter fun a => g a = 1).map e.toEmbedding).map f, 2^j) = _
  rw [Finset.sum_map,Finset.sum_map,Finset.sum_filter]
  have h : (∑ j, (g j).val * 2^j.val) = i.val :=
    (finFunctionFinEquiv_apply g).symm.trans
      (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply i))
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  have hf : f (e.toEmbedding j) = j.val := congrArg Fin.val (e.symm_apply_apply j)
  rw [hf]
  have ht : g j = 0 ∨ g j = 1 := by omega
  rcases ht with ht|ht <;> simp [ht]

theorem maskNumbers :
    (WireOrder.masks e).scan.keys = List.range (2^m) := by
  rw [WireOrder.scan_keys]
  change (subsets e).map (maskNumber e) = _
  simp only [subsets,TailEvaluation.masks,List.map_map,Function.comp_def,maskNumber_slot]
  simp

omit [DecidableEq I] in
theorem selectedNumbers (P : Finset (Fin m) → Prop) [DecidablePred P] :
    ((selectMasks P).map fun s => maskNumber e (e.finsetCongr s.val)) =
      (List.finRange (2^m)).filterMap fun i =>
        if P (RowMap.slot (Equiv.refl _) (le_refl _) i) then some i.val else none := by
  simp only [selectMasks,TailEvaluation.masks,List.map_filterMap,List.filterMap_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split
  · exact congrArg some (maskNumber_slot e i)
  · rfl

open BitListing

theorem supportSorted (E : Finset (Finset I)) :
    (EvaluationLayers.support e E).scan.keys.Pairwise (· ≤ ·) := by
  rw [WireOrder.scan_keys]
  let P := fun s => e.finsetCongr s ∈ E
  change ((selectMasks P).map _).map _ |>.Pairwise (· ≤ ·)
  rw [List.map_map]
  change ((selectMasks P).map fun s => maskNumber e (e.finsetCongr s.val)).Pairwise _
  rw [selectedNumbers]
  refine (List.pairwise_lt_finRange _).filterMap _ ?_
  intro i j h a ha b hb
  split at ha <;> split at hb <;> cases ha <;> cases hb
  exact Nat.le_of_lt h

/-- Sorting a supplied enumeration avoids searching the support for every mask. -/
def supportKeys {E : Finset (Finset I)} (xs : VisitOrder E) :=
  sortRecords (fun a b : ℕ => decide (a ≤ b)) m
    (xs.items.map fun x => maskNumber e x.val)

theorem supportKeys_spec {E : Finset (Finset I)} (xs : VisitOrder E) :
    (supportKeys e xs).value = (EvaluationLayers.support e E).scan.keys ∧
    (supportKeys e xs).work ≤ E.card*((5*m+1)*(m+1)) := by
  let f := fun x : E => maskNumber e x.val
  obtain ⟨p,h,b⟩ := sortRecords_spec (fun a b : ℕ => decide (a ≤ b)) m (xs.items.map f)
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp [le_total])
  simp only [decide_eq_true_eq] at h
  refine ⟨List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h (supportSorted e E)
    (p.trans ?_),?_⟩
  · rw [WireOrder.scan_keys]
    apply List.Perm.map f
    apply (List.perm_ext_iff_of_nodup xs.unique (EvaluationLayers.support e E).unique).mpr
    intro i
    exact iff_of_true (xs.all i) ((EvaluationLayers.support e E).all i)
  · have hl : xs.items.length = E.card :=
      (WireOrder.labels xs).length.trans (Fintype.card_coe E)
    let := Fintype.ofEquiv _ e
    have he : E.card ≤ 2^m := by
      simpa [← Fintype.card_congr e] using Finset.card_le_univ E
    rw [List.length_map,hl] at b
    exact b.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow he)) _)))

end QLDPCEncoding.AdditiveFFT
