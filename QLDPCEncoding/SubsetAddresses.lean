import QLDPCEncoding.TablePass

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT TailProjection

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def numericStage (i : Fin d) : Counted (List (ℕ × ℕ)) := do
  let masks ← bitMasks d
  let rows := masks.zipIdx.filterMap fun p =>
    if p.1[i.val]? = some true then none else some (p.2,p.2+2^i.val)
  (⟨rows,(d+1)+masks.length*(6*d+6)⟩ : Counted _)

theorem numericStage_work (i : Fin d) :
    (numericStage i).work ≤ 1+(d+1)+2^d*(8*d+9) := by
  simp only [numericStage,Counted.bind_work,(bitMasks_spec d).1,List.length_map,List.length_range]
  exact (Nat.add_le_add_right (bitMasks_spec d).2 _).trans_eq (by ring)

theorem numericStage_value (i : Fin d) :
    (numericStage i).value = (List.finRange (2^d)).filterMap fun k =>
      if i ∉ RowMap.slot (Equiv.refl _) (le_refl _) k then
        some (k.val,k.val+2^i.val) else none := by
  have h : (bitMasks d).value.zipIdx =
      (List.finRange (2^d)).map fun i => (digits d i.val,i.val) := by
    rw [(bitMasks_spec d).1]
    apply List.ext_getElem
    · simp
    intro k hk hk'
    simp [List.getElem_zipIdx]
  simp only [numericStage,Counted.bind_value,h,List.filterMap_map]
  congr 1
  funext k
  simp only [Function.comp_apply,digit_at i.isLt,Option.some.injEq,decide_eq_true_eq]
  have hm : i ∈ RowMap.slot (Equiv.refl _) (le_refl _) k ↔ k.val / 2^i.val % 2 = 1 := by
    change i ∈ Finset.univ.filter (fun j => finFunctionFinEquiv.symm k j = (1 : Fin 2)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
    rfl
  simp only [hm,ite_not]

omit [Fintype I] [DecidableEq I] in
theorem address_insert (v : Fin d ≃ I) (i : Fin d) (s : Finset (Fin d)) (h : i ∉ s) :
    maskNumber v (v.finsetCongr (insert i s)) =
      maskNumber v (v.finsetCongr s)+2^i.val := by
  let f : I ↪ ℕ := v.symm.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  change (∑ j ∈ (v.finsetCongr (insert i s)).map f, 2^j) =
    (∑ j ∈ (v.finsetCongr s).map f, 2^j)+_
  simp only [Equiv.finsetCongr_apply,Finset.sum_map,Finset.sum_insert h]
  rw [show f (v.toEmbedding i) = i.val from congrArg Fin.val (v.symm_apply_apply i),add_comm]

omit [Fintype I] in
theorem numericStage_eq (v : Fin d ≃ I) (i : Fin d) :
    (numericStage i).value = (numberedStage i).map fun g =>
      (maskNumber v (v.finsetCongr g.control),maskNumber v (v.finsetCongr g.target)) := by
  rw [numericStage_value]
  simp only [numberedStage,selectMasks,masks,List.map_filterMap,List.filterMap_map]
  congr 1
  funext k
  simp only [Function.comp_apply]
  split
  · rename_i h
    let s := RowMap.slot (Equiv.refl _) (le_refl _) k
    change some (k.val,k.val+2^i.val) = some
      (maskNumber v (v.finsetCongr s),maskNumber v (v.finsetCongr (insert i s)))
    rw [address_insert v i s h,maskNumber_slot]
  · rfl

def numericTransform (d : ℕ) := Counted.scan (List.finRange d).reverse numericStage

theorem numericTransform_work (d : ℕ) :
    (numericTransform d).work ≤ d*(1+(d+1)+2^d*(8*d+9)) := by
  apply (Counted.scan_work_le _ _ _ (fun i _ => numericStage_work i)).trans_eq
  simp

theorem numericTransform_eq (v : Fin (Fintype.card I) ≃ I) :
    (numericTransform (Fintype.card I)).value.flatten =
      (prefixLayers v).flatten.map (fun g =>
        ((maskIndex v g.control).val,(maskIndex v g.target).val)) := by
  simp only [numericTransform,Counted.scan_value,prefixLayers,CNOT.embedLayers,
    numberedTransform,List.map_flatten,List.map_map,Function.comp_def]
  exact congrArg List.flatten (List.map_congr_left fun i _ => numericStage_eq v i)

end QLDPCEncoding.TailEvaluation
