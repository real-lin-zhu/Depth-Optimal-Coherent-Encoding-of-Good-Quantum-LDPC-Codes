import QLDPCEncoding.ForestDirectory
import QLDPCEncoding.BatchedEvaluation

namespace QLDPCEncoding.AdditiveFFT.WireOrder
variable {X Y : Type} {a b m : ℕ} {x : WireOrder X} {y : WireOrder Y}

def Light (o : WireOrder X) (m a : ℕ) : Prop :=
  o.visits ≤ a * (1+2^m+o.size)

theorem Light.mono (hx : x.Light m a) (h : a ≤ b) : x.Light m b :=
  Nat.le_trans hx (Nat.mul_le_mul_right _ h)

theorem Light.append (hx : x.Light m a) (hy : y.Light m b) :
    (x.append y).Light m (a+b+3) := by
  unfold Light at *
  rw [append_visits,append_size]
  simp only [add_mul,mul_add] at hx hy ⊢
  omega

theorem lightRaw (h : x.visits = 1+x.size) : x.Light m 1 := by
  unfold Light
  rw [one_mul,h]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

theorem lightEmpty : WireOrder.empty.Light m 1 := lightRaw rfl

theorem lightRows {T : X → Type} [DecidableEq X] (o : WireOrder X)
    (f : ∀ i, WireOrder (T i)) (hx : o.visits = 1+o.size) (hs : o.size ≤ 2^m)
    (hf : ∀ i, (f i).visits = 1+(f i).size) : (family o f).Light m 14 := by
  have hv := family_bound o f (a := 1) (b := 1) (fun i => by rw [one_mul,hf])
  rw [hx] at hv
  unfold Light
  omega

theorem lightActive [DecidableEq X] {n : ℕ} (e : Fin n ≃ X) (k : ℕ) (h : n ≤ m) :
    (active e k).size ≤ 2^m := by
  let := Fintype.ofEquiv _ e
  rw [size,length]
  apply le_trans (Fintype.card_le_of_injective (fun s : Active X k => s.val)
    Subtype.val_injective)
  rw [Fintype.card_finset,← Fintype.card_congr e,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) h

end QLDPCEncoding.AdditiveFFT.WireOrder
