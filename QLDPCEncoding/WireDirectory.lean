import QLDPCEncoding.BlockOutput
import QLDPCEncoding.DirectoryCost

namespace QLDPCEncoding.AdditiveFFT.WireOrder
open BitListing
variable {X : Type} (o : WireOrder X)

def code : X ↪ ℕ := o.tag.encode.trans ⟨Fin.val,Fin.val_injective⟩

def directory :=
  ((List.finRange o.scan.keys.length).map (Fin.cast (show o.scan.keys.length = o.items.length
    from o.scan_length))).zip o.scan.keys

theorem directory_base :
    o.directory = (List.finRange o.items.length).zip o.scan.keys := by
  unfold directory
  congr 1
  apply List.ext_getElem
  · simp [scan_length,size]
  intro i hi hj
  simp only [List.getElem_map,List.getElem_finRange]
  rfl

def directoryWork (w : ℕ) := (o.visits + 6*(1+o.scan.keys.length)) * (w+1)^2

theorem scan_keys : o.scan.keys = o.items.map o.code := o.correct.2

theorem directory_eq :
    o.directory = blockSources o.code (Function.Embedding.refl X)
      o.position.toEmbedding o.items := by
  rw [directory_base,scan_keys]
  apply List.ext_getElem
  · simp [blockSources]
  intro i hi hi'
  have h : i < o.items.length := by simpa [blockSources] using hi'
  simp only [List.getElem_zip,List.getElem_finRange,List.getElem_map,blockSources]
  exact Prod.ext (o.position.apply_symm_apply ⟨i,h⟩).symm rfl

def writeLayers (w : ℕ) (ls : List (List (CNOT X))) :=
  let r := outputRows w o.code o.directory (ls.map (List.map fun g => (g.control,g.target)))
  (⟨r.value,o.directoryWork w + r.work⟩ : Counted _)

set_option maxHeartbeats 800000 in
theorem writeLayers_spec (h : 0 < o.items.length) (w : ℕ) (ls : List (List (CNOT X))) :
    (o.writeLayers w ls).value = some (layered (gate o.position) ls).value ∧
    (o.writeLayers w ls).work ≤ o.directoryWork w + outputBudget w o.items.length ls.flatten.length
      ls.length o.items.length := by
  obtain ⟨he,hb⟩ := lookupPlaced h w o.code (Function.Embedding.refl X)
    o.position.toEmbedding o.items (limit := o.tag.bound) (fun x _ => o.all x)
    o.directory (by rw [directory_eq]) ls
    (fun p _ => ⟨(o.tag.encode p.1).isLt,(o.tag.encode p.2).isLt⟩)
  change (resolveRows w o.code o.directory (ls.map (List.map fun g => (g.control,g.target)))).value = _ at he
  simp only [writeLayers,outputRows,Counted.bind_value,Counted.bind_work,he,
    Counted.pure_value,Counted.pure_work,Nat.add_zero]
  constructor
  · simp only [layered,listWithWork_value,list,List.flatMap_map,
      CNOT.embedLayers]
    rfl
  · have hd : o.directory.length = o.items.length := by simp [directory_base,scan_keys]
    simp only [hd,List.length_map,← List.map_flatten] at hb
    apply Nat.add_le_add_left
    unfold outputBudget
    apply Nat.add_le_add hb
    have hw := layered_work (writePair (m := o.items.length)) (2*Nat.clog 2 o.items.length) 10
      (by intro g; simp [writePair,wire_width,two_mul])
      (fun g => concatWithWork_work_le _ _ 1 (by simp [wire_width]; exact Nat.le_succ _)
        (by simp [wire_width]; exact Nat.le_succ _))
      ((CNOT.embedLayers o.position.toEmbedding ls).map (List.map BitListing.pairs))
    simp only [List.length_map,← List.map_flatten,CNOT.embedLayers_depth,
      CNOT.embedLayers_gateCount] at hw ⊢
    exact hw

end QLDPCEncoding.AdditiveFFT.WireOrder
