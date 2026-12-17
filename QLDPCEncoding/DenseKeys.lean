import QLDPCEncoding.CompactKeys
import QLDPCEncoding.BlockOutput

namespace QLDPCEncoding.BitListing
variable {n : ℕ} {X : Type}

def keysOf (key : X → ℕ) (rows : List (List (X × X))) :=
  rows.flatten.flatMap fun p => [key p.1,key p.2]

theorem keysOf_length (key : X → ℕ) (rows : List (List (X × X))) :
    (keysOf key rows).length = 2*rows.flatten.length := by
  unfold keysOf
  induction rows.flatten with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp; omega

def bounded (hn : 0 < n) (i : ℕ) : Fin n :=
  if hi : i < n then ⟨i,hi⟩ else ⟨0,hn⟩

def denseTable (hn : 0 < n) (ks : List ℕ) :=
  ks.zipIdx.map fun p => (bounded hn p.2,p.1)

theorem denseLookup (hn : 0 < n) (w : ℕ) (key : X → ℕ) (rows : List (List (X × X)))
    (ks : List ℕ) (hu : ks.Nodup) (hall : ∀ k, k ∈ ks ↔ k ∈ keysOf key rows) :
    let table := denseTable hn ks
    let f := fun x => bounded hn (ks.idxOf (key x))
    (resolveRows w key table rows).value = some
      (rows.map (List.map fun p => (f p.1,f p.2))) ∧
    (resolveRows w key table rows).work ≤
      resolveBudget w rows.flatten.length rows.length ks.length := by
  intro table f
  have hit (k : ℕ) (hk : k ∈ keysOf key rows) : (bounded hn (ks.idxOf k),k) ∈ table := by
    have hi := List.idxOf_lt_length_iff.mpr ((hall k).mpr hk)
    have h : ks.idxOf k < ks.zipIdx.length := by simpa
    apply List.mem_map.mpr
    refine ⟨_,List.getElem_mem (l := ks.zipIdx) h,?_⟩
    simp only [List.getElem_zipIdx,Nat.zero_add,List.getElem_idxOf hi]
  have len : table.length = ks.length := by simp [table,denseTable]
  rw [← len]
  apply resolveRows_spec w key table rows (fun k => bounded hn (ks.idxOf k))
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx,Nat.zero_add]
    exact congrArg (bounded hn) (List.get_idxOf hu ⟨j,hj⟩).symm
  · intro p hp
    exact ⟨hit _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩),
      hit _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)⟩

end QLDPCEncoding.BitListing
