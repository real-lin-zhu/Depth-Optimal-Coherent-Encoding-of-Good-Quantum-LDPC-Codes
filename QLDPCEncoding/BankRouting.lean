import QLDPCEncoding.WireDirectory
import QLDPCEncoding.PlacedLines

namespace QLDPCEncoding.AdditiveFFT.WireOrder
open BitListing
variable {X Y U V : Type} {n : ℕ}

structure Routing (o : WireOrder X) (e : X ≃ Y) where
  targets : List Y
  correct : targets = o.items.map e

def identityRouting (o : WireOrder X) : Routing o (Equiv.refl X) :=
  ⟨o.items,by simp⟩

def offsetRouting (o : WireOrder X) : Routing o o.position :=
  ⟨List.finRange o.items.length,by
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_finRange,List.getElem_map]
    have h : i < o.items.length := by simpa using hi
    exact (o.position.apply_symm_apply ⟨i,h⟩).symm⟩

namespace Routing
variable {o : WireOrder X} {p : WireOrder U} {e : X ≃ Y} {f : U ≃ V}
    (r : Routing o e) (s : Routing p f)

def append : Routing (o.append p) (e.sumCongr f) :=
  ⟨r.targets.map Sum.inl ++ s.targets.map Sum.inr,by
    simp only [r.correct,s.correct,WireOrder.append,List.map_append,List.map_map]
    rfl⟩

def sources (place : Y ↪ Fin n) :=
  (r.targets.map place).zip o.scan.keys

theorem sources_eq (place : Y ↪ Fin n) :
    r.sources place = blockSources o.code (Function.Embedding.refl X)
      (e.toEmbedding.trans place) o.items := by
  rw [sources,r.correct,scan_keys,List.map_map,blockSources]
  induction o.items with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,ih]
    rfl

def routeLayers (place : Y ↪ Fin n) (w : ℕ) (ls : List (List (CNOT X))) :=
  let t := resolveRows w o.code (r.sources place)
    (ls.map (List.map fun g => (g.control,g.target)))
  (⟨t.value,o.directoryWork w + t.work⟩ : Counted _)

theorem routeLayers_spec (place : Y ↪ Fin n) (hn : 0 < n) (w : ℕ)
    (ls : List (List (CNOT X))) :
    let z := r.routeLayers place w ls
    z.value = some ((CNOT.embedLayers (e.toEmbedding.trans place) ls).map
      (List.map BitListing.pairs)) ∧
    z.work ≤ o.directoryWork w + resolveBudget w ls.flatten.length ls.length o.size := by
  obtain ⟨he,hw⟩ := lookupPlaced hn w o.code (Function.Embedding.refl X)
    (e.toEmbedding.trans place) o.items (limit := o.tag.bound) (fun x _ => o.all x)
    (r.sources place) (by rw [sources_eq]) ls
    (fun p _ => ⟨(o.tag.encode p.1).isLt,(o.tag.encode p.2).isLt⟩)
  have hl : (r.sources place).length = o.size := by
    rw [sources_eq,blockSources,List.length_map]; rfl
  simp only [hl,List.length_map,← List.map_flatten] at hw
  exact ⟨he,Nat.add_le_add_left hw _⟩

end Routing
end QLDPCEncoding.AdditiveFFT.WireOrder
