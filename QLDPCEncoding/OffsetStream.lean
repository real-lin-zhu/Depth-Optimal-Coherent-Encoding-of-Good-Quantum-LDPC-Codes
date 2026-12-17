import QLDPCEncoding.VisitIndex
import QLDPCEncoding.MaskCounter

namespace QLDPCEncoding.AdditiveFFT.VisitIndex
open TailEvaluation

/-- Advance one binary digit vector along a list without first constructing
a separate integer length. -/
def advance {X : Type} : List X → List Bool → Counted (List Bool)
  | [],bs => ⟨bs,1⟩
  | _::xs,bs =>
    let a := increment bs
    let t := advance xs a.value
    ⟨t.value,a.work+2+t.work⟩

theorem advance_spec {X : Type} (xs : List X) (w start : ℕ) :
    let z := advance xs (digits w start)
    z.value = digits w (start+xs.length) ∧ z.work ≤ 1+xs.length*(2*w+3) := by
  induction xs generalizing start with
  | nil => simp [advance]
  | cons x xs ih =>
    obtain ⟨he,hw⟩ := increment_spec w start
    obtain ⟨a,b⟩ := ih (start+1)
    simp only [advance,he,a,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨by congr 1; omega,by omega⟩

variable {K : Type} {V : K → Type} {p : ∀ i, VisitOrder (V i)}

def offsets (p : ∀ i, VisitOrder (V i)) (w : ℕ) :
    List K → List Bool → Counted (List (List Bool))
  | [],_ => ⟨[],0⟩
  | i::is,bs =>
    let a := advance (p i).items bs
    let z := offsets p w is a.value
    ⟨bs::z.value,a.work+w+2+z.work⟩

theorem offsets_spec (b : ∀ i, VisitIndex (p i)) (is : List K) (w start : ℕ) (hw : 1 ≤ w) :
    let z := offsets p w is (digits w start)
    z.value = (directory b is start).map (fun x => digits w x.2.1) ∧
    z.work ≤ ((is.map fun i => (p i).items.length).sum*5 + is.length*4)*w := by
  induction is generalizing start with
  | nil => simp [offsets,directory]
  | cons i is ih =>
    obtain ⟨ha,hb⟩ := advance_spec (p i).items w start
    obtain ⟨he,ht⟩ := ih (start+(p i).items.length)
    simp only [offsets,ha,directory,List.map_cons,he,List.sum_cons,List.length_cons]
    refine ⟨trivial,?_⟩
    nlinarith only [hw,hb,ht,Nat.mul_le_mul_left (p i).items.length hw]

theorem directory_fits (b : ∀ i, VisitIndex (p i)) (is : List K) (start w : ℕ)
    (h : start + (is.map fun i => (p i).items.length).sum < 2^w) :
    ∀ x ∈ directory b is start, x.2.1 < 2^w := by
  induction is generalizing start with
  | nil => simp [directory]
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons] at h
    rw [directory,List.forall_mem_cons]
    exact ⟨by dsimp; omega,ih _ (by omega)⟩

end QLDPCEncoding.AdditiveFFT.VisitIndex
