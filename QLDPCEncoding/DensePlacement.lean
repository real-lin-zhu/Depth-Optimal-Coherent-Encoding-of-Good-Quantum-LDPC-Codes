import QLDPCEncoding.DenseKeys
import Mathlib.Logic.Equiv.Fintype

namespace QLDPCEncoding.BitListing
variable {n : ℕ} {X V W : Type}

/-- Reorder the existing wires so that the used keys occupy an initial
segment, without allocating any extra sites. -/
theorem extendLayout (hn : 0 < n) (name : V ↪ ℕ) (place : V ↪ Fin n)
    (ks : List ℕ) (hu : ks.Nodup) (hs : ∀ k ∈ ks, ∃ v, name v = k) :
    ks.length ≤ n ∧ ∃ e : Equiv.Perm (Fin n),
      ∀ v, name v ∈ ks → e (place v) = bounded hn (ks.idxOf (name v)) := by
  choose a ha using fun i : Fin ks.length => hs (ks.get i) (List.get_mem ks i)
  have hi : Function.Injective a := by
    intro i j h
    exact (List.nodup_iff_injective_get.mp hu) ((ha i).symm.trans
      ((congrArg name h).trans (ha j)))
  have hl : ks.length ≤ n := by
    simpa using Fintype.card_le_of_injective (place ∘ a) (place.injective.comp hi)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (place ∘ a)
    (Fin.castLE hl) (place.injective.comp hi) (Fin.castLE_injective hl)
  refine ⟨hl,e,?_⟩
  intro v hv
  have h := List.idxOf_lt_length_iff.mpr hv
  let i : Fin ks.length := ⟨ks.idxOf (name v),h⟩
  have heq : a i = v := name.injective ((ha i).trans (List.getElem_idxOf h))
  have h' := he i
  rw [Function.comp_apply,heq] at h'
  rw [h',bounded,dif_pos (h.trans_le hl)]
  rfl

theorem densePlacement (hn : 0 < n) (key : X ↪ ℕ)
    {rows : List (List (X × X))} {start : ℕ} {ls : List (List (CNOT W))}
    (h : LayerBlock rows start ls) (addr : W ≃ Fin n)
    (ks : List ℕ) (hu : ks.Nodup) (hall : ∀ k, k ∈ ks ↔ k ∈ keysOf key rows) :
    ks.length ≤ n ∧ ∃ e : W ≃ Fin n,
      let f := fun x => bounded hn (ks.idxOf (key x))
      rows.map (List.map fun p => (f p.1,f p.2)) =
        window start rows.length (CNOT.embedLayers e.toEmbedding ls) := by
  obtain ⟨U,names,place,L,a,b,rfl,rfl,rfl⟩ := h
  let name := names.trans key
  let pos := place.trans addr.toEmbedding
  have hs : ∀ k ∈ ks, ∃ v, name v = k := by
    intro k hk
    obtain ⟨p,hp,hk'⟩ := List.mem_flatMap.mp ((hall k).mp hk)
    obtain ⟨l,hl,hp'⟩ := List.mem_flatten.mp hp
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk'
    rcases hk' with h|h
    · exact ⟨g.control,h.symm⟩
    · exact ⟨g.target,h.symm⟩
  obtain ⟨hlen,e,he⟩ := extendLayout hn name pos ks hu hs
  refine ⟨hlen,addr.trans e,?_⟩
  intro f
  let emb := (addr.trans e).toEmbedding
  have cut : ((CNOT.embedLayers emb (a ++ CNOT.embedLayers place L ++ b)).drop a.length).take
      L.length = CNOT.embedLayers emb (CNOT.embedLayers place L) := by
    rw [List.append_assoc]
    have hmap (ys zs : List (List (CNOT W))) :
        CNOT.embedLayers emb (ys ++ zs) = CNOT.embedLayers emb ys ++ CNOT.embedLayers emb zs :=
      List.map_append
    rw [hmap,hmap,← CNOT.embedLayers_depth emb a,List.drop_append_length]
    simpa only [CNOT.embedLayers_depth] using
      (show (CNOT.embedLayers emb (CNOT.embedLayers place L) ++ CNOT.embedLayers emb b).take
        (CNOT.embedLayers emb (CNOT.embedLayers place L)).length = _ from List.take_append_length)
  rw [window,List.length_map,cut]
  simp only [CNOT.embedLayers,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro l hl
  apply List.map_congr_left
  intro g hg
  have hmem := List.mem_flatten.mpr ⟨_,List.mem_map_of_mem
    (f := List.map (fun g : CNOT U => (names g.control,names g.target))) hl,
    List.mem_map_of_mem hg⟩
  exact Prod.ext (he g.control ((hall _).mpr
    (List.mem_flatMap.mpr ⟨_,hmem,by simp [name]⟩))).symm
    (he g.target ((hall _).mpr (List.mem_flatMap.mpr ⟨_,hmem,by simp [name]⟩))).symm

end QLDPCEncoding.BitListing
