import QLDPCEncoding.DirectoryWords

namespace QLDPCEncoding.AdditiveFFT.KeyBlock
open TailEvaluation BinaryAddress FastLine.NumericRows

abbrev Output := Counted (List Bool × List (List Bool))

def Covers (w prior : ℕ) (z : KeyBlock) (s : Output) : Prop :=
  s.value = (digits (w+1) z.span,z.keys.map (digits (w+1))) ∧
  prior * recordPrice w + s.work ≤ z.work * recordPrice w

def joinBits (w : ℕ) (o : KeyBlock) (xs : List KeyBlock) : Output :=
  let b := maximumBits w (xs.map span)
  let s := entry w b.value o.span 0
  let r := rowWords w b.value (o.keys.zip xs)
  ⟨(s.value,r.value),b.work+s.work+r.work⟩

private theorem spanEntry (w i b : ℕ) (hi : i ≤ 2^w) :
    (entry w (digits (w+1) b) i 0).value = digits (w+1) (i*b) ∧
    (entry w (digits (w+1) b) i 0).work ≤ recordPrice w := by
  obtain ⟨a,c⟩ := LabelQuery.affine_spec (w+1) 0 b i
    (by rw [pow_succ]; have : 0 < 2^w := (by positivity); omega)
  rw [zero_add,mul_comm b i] at a
  exact ⟨a,c.trans (by unfold recordPrice; omega)⟩

private theorem fits {X : Type} (o : WireOrder X) (w : ℕ) (h : o.scan.span ≤ 2^w)
    (i : ℕ) (hi : i ∈ o.scan.keys) : i < 2^(w+1) := by
  have := valid o i hi
  rw [pow_succ]
  omega

theorem joinBits_spec {X : Type} (o : WireOrder X) (w : ℕ) (xs : List KeyBlock)
    (h : o.scan.span ≤ 2^w) (hx : ∀ x ∈ xs, x.span ≤ 2^w) :
    Covers w (o.scan.work+(xs.map work).sum) (o.scan.join xs) (joinBits w o.scan xs) := by
  let b := (xs.map span).foldr max 0
  obtain ⟨hm,hc,_⟩ := maximumBits_spec w (xs.map span) (by
    intro i hi
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hi
    exact hx x hx')
  rw [List.length_map] at hc
  obtain ⟨hs,ht⟩ := spanEntry w o.scan.span b h
  obtain ⟨ha,hb⟩ := rowWords_spec w b (o.scan.keys.zip xs)
    (fun p hp => fits o w h p.1 ((List.of_mem_zip hp).1))
  unfold b at hs ha ht hb
  simp only [Covers,joinBits,hm,hs,ha,join]
  refine ⟨rfl,?_⟩
  change _ ≤ (_ + 12*(1+xs.length+(rowKeys b (o.scan.keys.zip xs)).length))*recordPrice w
  unfold b
  have := Nat.mul_le_mul_right (recordPrice w) (show 1 ≤ 1+xs.length by omega)
  rw [one_mul] at this
  rw [Nat.add_mul _ (12 * _), Nat.mul_assoc 12, Nat.add_mul (1+xs.length)]
  omega

def productBits (w : ℕ) (x y : KeyBlock) : Output :=
  let b := digits (w+1) y.span
  let s := entry w b x.span 0
  let r := rowWords w b (x.keys.map fun i => (i,y))
  ⟨(s.value,r.value),s.work+r.work⟩

theorem productBits_spec {X : Type} (o : WireOrder X) (w : ℕ) (y : KeyBlock)
    (h : o.scan.span ≤ 2^w) :
    Covers w (o.scan.work+y.work) (o.scan.product y) (productBits w o.scan y) := by
  obtain ⟨hs,ht⟩ := spanEntry w o.scan.span y.span h
  obtain ⟨ha,hb⟩ := rowWords_spec w y.span (o.scan.keys.map fun i => (i,y)) (by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact fits o w h i hi)
  simp only [Covers,productBits,hs,ha,rowKeys,List.flatMap_map,product] at *
  refine ⟨trivial,?_⟩
  rw [Nat.add_mul _ (_ * _),Nat.mul_assoc 6,Nat.add_mul (1+_),Nat.add_mul 1,one_mul]
  omega

def appendBits (w : ℕ) (x y : KeyBlock) : Output :=
  let a := digits (w+1) x.span
  let add := fun j => plus a (digits (w+1) j) false
  let s := add y.span
  let r := Counted.scan y.keys add
  ⟨(s.value,x.keys.map (digits (w+1)) ++ r.value),s.work+r.work+x.keys.length*(w+1)⟩

theorem appendBits_spec (w : ℕ) (x y : KeyBlock) :
    Covers w (x.work+y.work) (x.append y) (appendBits w x y) := by
  have ha := Counted.scan_work_le y.keys
    (fun j => plus (digits (w+1) x.span) (digits (w+1) j) false) (recordPrice w)
    (fun j _ => (plus_spec (w+1) x.span j false).2.le.trans (by unfold recordPrice; nlinarith))
  have hp : 8*(w+1)+1 ≤ recordPrice w := by unfold recordPrice; nlinarith
  have hx := Nat.mul_le_mul_left x.keys.length (show w+1 ≤ recordPrice w by omega)
  simp only [Covers,appendBits,append,Counted.scan_value,List.map_append,List.map_map,
    Function.comp_def,(plus_spec _ _ _ false).1,(plus_spec _ _ _ false).2,Bool.toNat_false,add_zero]
  refine ⟨trivial,?_⟩
  rw [Nat.add_mul _ (_ * _),Nat.mul_assoc 3,Nat.add_mul (1+_),Nat.add_mul 1,one_mul]
  omega

end QLDPCEncoding.AdditiveFFT.KeyBlock
