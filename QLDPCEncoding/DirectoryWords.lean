import QLDPCEncoding.BinaryLabels
import QLDPCEncoding.AddressDifference
import QLDPCEncoding.RecordPrice
import QLDPCEncoding.WireOrder

namespace QLDPCEncoding.AdditiveFFT.KeyBlock
open TailEvaluation BinaryAddress FastLine.NumericRows

theorem valid {X : Type} (o : WireOrder X) (i : ℕ) (hi : i ∈ o.scan.keys) :
    i < o.scan.span := by
  rw [o.correct.2] at hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  rw [o.correct.1]
  exact (o.tag.encode x).isLt

def maximumBits (w : ℕ) : List ℕ → Counted (List Bool)
  | [] => ⟨digits (w+1) 0,w+1⟩
  | x::xs =>
    let t := maximumBits w xs
    let a := digits (w+1) x
    let b := subtractBits a t.value false
    ⟨if b.value.1 then t.value else a,t.work+b.work+2*(w+1)⟩

theorem maximumBits_spec (w : ℕ) (xs : List ℕ) (h : ∀ i ∈ xs, i ≤ 2^w) :
    (maximumBits w xs).value = digits (w+1) (xs.foldr max 0) ∧
    (maximumBits w xs).work ≤ (1+xs.length)*recordPrice w ∧ xs.foldr max 0 ≤ 2^w := by
  induction xs with
  | nil => simp [maximumBits,recordPrice]; nlinarith
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih (fun i hi => h i (by simp [hi]))
    have hx := h x (by simp)
    have hp : 0 < 2^w := by positivity
    obtain ⟨d,_,e⟩ := subtractBits_spec (w+1) x (xs.foldr max 0) false
      (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    simp only [maximumBits,a,d,e,Bool.toNat_false,add_zero,decide_eq_true_eq,
      List.foldr_cons,List.length_cons]
    refine ⟨?_,?_,max_le hx c⟩
    · split
      · next hl => rw [max_eq_right hl.le]
      · next hl => rw [max_eq_left (le_of_not_gt hl)]
    · have hh : 10*(w+1)+1+2*(w+1) ≤ recordPrice w := by unfold recordPrice; nlinarith
      rw [← Nat.add_assoc 1 xs.length 1, Nat.add_mul, one_mul]
      omega

def rowKeys (b : ℕ) (rs : List (ℕ × KeyBlock)) :=
  rs.flatMap fun p => p.2.keys.map (fun j => j+b*p.1)

def entry (w : ℕ) (b : List Bool) (i j : ℕ) : Counted (List Bool) :=
  let z := BinaryAddress.combine (w+1) b (digits (w+1) i) (digits (w+1) j)
  ⟨z.value,z.work+3*(w+1)⟩

def rowWords (w : ℕ) (b : List Bool) : List (ℕ × KeyBlock) → Counted (List (List Bool))
  | [] => pure []
  | (i,x)::xs =>
    let a := Counted.scan x.keys (entry w b i)
    let t := rowWords w b xs
    ⟨a.value ++ t.value,a.work+t.work⟩

theorem rowWords_spec (w b : ℕ) (rs : List (ℕ × KeyBlock))
    (h : ∀ p ∈ rs, p.1 < 2^(w+1)) :
    (rowWords w (digits (w+1) b) rs).value = (rowKeys b rs).map (digits (w+1)) ∧
    (rowWords w (digits (w+1) b) rs).work ≤ (rowKeys b rs).length * recordPrice w := by
  induction rs with
  | nil => simp [rowWords,rowKeys]
  | cons p xs ih =>
    obtain ⟨i,x⟩ := p
    obtain ⟨a,c⟩ := ih (fun j hj => h j (by simp [hj]))
    have hi : i < 2^(w+1) := h (i,x) (by simp)
    simp only [rowWords,Counted.scan_value,a,rowKeys,List.flatMap_cons,List.map_append,
      List.map_map,Function.comp_def,List.length_append,List.length_map,Nat.add_mul]
    constructor
    · exact congrArg (· ++ _) (List.map_congr_left fun j _ =>
        (LabelQuery.affine_spec (w+1) j b i hi).1)
    · refine Nat.add_le_add (Counted.scan_work_le _ _ _ fun j _ => ?_) c
      exact (LabelQuery.affine_spec (w+1) j b i hi).2.trans
        (by unfold recordPrice; omega)

end QLDPCEncoding.AdditiveFFT.KeyBlock
