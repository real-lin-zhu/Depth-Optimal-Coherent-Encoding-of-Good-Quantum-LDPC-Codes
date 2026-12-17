import QLDPCEncoding.CompiledStorage

namespace QLDPCEncoding.AdditiveFFT.WireOrder

variable {K X Y : Type} {T : K → Type} {n b : ℕ}

/-- Ratio between the tag space and the number of occupied wires. -/
def Fits (o : WireOrder X) (b : ℕ) := o.tag.bound ≤ b * o.items.length

theorem Fits.mono {o : WireOrder X} {a : ℕ} (h : o.Fits a) (ha : a ≤ b) :
    o.Fits b := Nat.le_trans h (Nat.mul_le_mul_right _ ha)

theorem Fits.append {x : WireOrder X} {y : WireOrder Y} (hx : x.Fits b) (hy : y.Fits b) :
    (x.append y).Fits b := by
  change x.tag.bound + y.tag.bound ≤ b * (x.items.map Sum.inl ++
    y.items.map (Sum.inr : Y → X ⊕ Y)).length
  rw [List.length_append,List.length_map,List.length_map,mul_add]
  exact Nat.add_le_add hx hy

theorem densePairs {x : WireOrder X} {y : WireOrder Y} (hx : x.Fits 1) (hy : y.Fits 1) :
    (x.pairs y).Fits 1 := by
  letI := Fintype.ofEquiv _ x.position.symm
  letI := Fintype.ofEquiv _ y.position.symm
  unfold Fits at *
  rw [one_mul,length] at hx hy
  rw [one_mul,length,Fintype.card_prod]
  exact Nat.mul_le_mul hx hy

theorem denseNumbered (e : Fin n ≃ X) : (numbered e).Fits 1 := by
  letI := Fintype.ofEquiv _ e
  unfold Fits
  rw [one_mul,length,← Fintype.card_congr e,Fintype.card_fin]
  exact le_rfl

theorem denseMasks [DecidableEq X] (e : Fin n ≃ X) : (masks e).Fits 1 := by
  letI := Fintype.ofEquiv _ e
  unfold Fits
  rw [one_mul,length,Fintype.card_finset,← Fintype.card_congr e,Fintype.card_fin]
  exact le_rfl

theorem fitsEmpty : empty.Fits b := Nat.zero_le _

theorem fitsFamily [DecidableEq K] (o : WireOrder K) (f : ∀ i, WireOrder (T i))
    (h : ∀ i, (f i).Fits b) :
    (family o f).Fits (o.tag.bound*b) := by
  let z := family o f
  have hf (i : K) : (f i).items.length ≤ z.items.length := by
    letI : Fintype K := Fintype.ofEquiv _ o.position.symm
    letI : ∀ i, Fintype (T i) := fun j => Fintype.ofEquiv _ (f j).position.symm
    rw [length,length]
    exact Fintype.card_le_of_injective (Sigma.mk i) (by
      intro x y e
      exact eq_of_heq (Sigma.mk.inj e).2)
  have hm (l : List K) :
      (l.map fun i => (f i).tag.bound).foldr max 0 ≤ b*z.items.length := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons i l ih =>
      exact max_le (Nat.le_trans (h i) (Nat.mul_le_mul_left _ (hf i))) ih
  unfold Fits
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (hm o.items)

theorem denseLocal {x : WireOrder X} {y : WireOrder Y} (hx : x.Fits 1) (hy : y.Fits 1)
    (p : ℕ) : (localSpace x y p).Fits 1 := by
  have hz := denseMasks (Equiv.refl (Fin p))
  exact (densePairs hx hz).append ((densePairs hx fitsEmpty).append
    ((densePairs hy hz).append (fitsEmpty.append (densePairs hy fitsEmpty))))

end QLDPCEncoding.AdditiveFFT.WireOrder
