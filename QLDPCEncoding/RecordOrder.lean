import QLDPCEncoding.RecordMerge
import QLDPCEncoding.PhysicalListing

namespace QLDPCEncoding.BitListing
variable {α : Type}

/-- Offsets in the final stream distinguish identical gates at
different positions. A marker precedes each layer, even an empty one. -/
def marked : List (List α) → List (Option α)
  | [] => []
  | l::ls => none :: (l.map some ++ marked ls)

theorem marked_length (ls : List (List α)) :
    (marked ls).length = ls.length + ls.flatten.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [marked,List.length_cons,List.length_append,List.length_map,
      List.flatten_cons,ih]
    omega

def unpack : List (Option α) → List α × List (List α)
  | [] => ([],[])
  | none::xs =>
    let p := unpack xs
    ([],p.1 :: p.2)
  | some x::xs =>
    let p := unpack xs
    (x::p.1,p.2)

theorem unpack_marked (ls : List (List α)) : unpack (marked ls) = ([],ls) := by
  have h (l : List α) (xs : List (Option α)) :
      unpack (l.map some ++ xs) = (l ++ (unpack xs).1,(unpack xs).2) := by
    induction l with
    | nil => simp
    | cons x l ih => simp [unpack,ih]
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [marked,unpack,h,ih]

def keyLE (x y : α × ℕ) := decide (x.2 ≤ y.2)

theorem restore (w : ℕ) (xs : List α) (records : List (α × ℕ))
    (h : records.Perm xs.zipIdx) :
    let r := sortRecords keyLE w records
    r.value = xs.zipIdx ∧
      r.work ≤ xs.length*((5*Nat.clog 2 xs.length+1)*(w+1)) := by
  have ht (x y z : α × ℕ) : keyLE x y → keyLE y z → keyLE x z := by
    simp only [keyLE,decide_eq_true_eq]
    exact le_trans
  have ha (x y : α × ℕ) : keyLE x y || keyLE y x := by
    simp [keyLE,le_total]
  obtain ⟨hp,hs,hw⟩ := sortRecords_spec keyLE w records ht ha
  have hl := h.length_eq.trans List.length_zipIdx
  rw [hl] at hw
  refine ⟨List.Perm.eq_of_pairwise ?_ hs ?_ (hp.trans h),hw⟩
  · intro x y hx hy hx' hy'
    have he := (hp.trans h).mem_iff.mp hx
    rw [List.mem_zipIdx_iff_getElem?] at he hy
    simp only [keyLE,decide_eq_true_eq] at hx' hy'
    have e := le_antisymm hx' hy'
    rw [e] at he
    exact Prod.ext (Option.some.inj (he.symm.trans hy)) e
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [keyLE,List.getElem_zipIdx,hij.le]

def recoverLayers (bits : ℕ) (rs : List (Option α × ℕ)) : Counted (List (List α)) := do
  let w := bits+1+Nat.clog 2 rs.length
  let r ← sortRecords keyLE w rs
  (⟨(unpack (r.map Prod.fst)).2,rs.length*(2*w+2)⟩ : Counted _)

theorem recoverLayers_spec (bits : ℕ) (ls : List (List α)) (rs : List (Option α × ℕ))
    (h : rs.Perm (marked ls).zipIdx) :
    let m := ls.length + ls.flatten.length
    let r := recoverLayers bits rs
    r.value = ls ∧ r.work ≤ m*((5*Nat.clog 2 m+3)*(bits+2+Nat.clog 2 m)) := by
  intro m r
  have hl : rs.length = m := h.length_eq.trans (List.length_zipIdx.trans (marked_length _))
  obtain ⟨he,hw⟩ := restore (bits+1+Nat.clog 2 rs.length) _ _ h
  unfold r recoverLayers
  simp only [Counted.bind_value,Counted.bind_work,he,List.zipIdx_map_fst,unpack_marked,true_and]
  apply (Nat.add_le_add_right hw _).trans
  rw [hl,show (marked ls).length = m from marked_length ls]
  exact le_of_eq (by ring)

end QLDPCEncoding.BitListing
