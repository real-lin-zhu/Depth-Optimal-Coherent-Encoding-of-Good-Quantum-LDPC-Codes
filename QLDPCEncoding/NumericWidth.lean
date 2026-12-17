import QLDPCEncoding.NumericAssembly

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT TailProjection

def extent (n : ℕ) (a : NumericRows) := 2*n+a.span

def Bounded (bound : ℕ) (a : NumericRows) :=
  ∀ p ∈ a.layers.flatten, p.1 < bound ∧ p.2 < bound

theorem bounded_ofRows {I : Type} [DecidableEq I] (o : VisitOrder I) (a : TailImage I)
    {b : ℕ} (hb : extent o.items.length (ofRows o a) ≤ b) :
    Bounded b (ofRows o a) := by
  intro p hp
  simp only [ofRows,points,← List.map_flatten,List.mem_map] at hp
  obtain ⟨g,_,rfl⟩ := hp
  have hc : ∀ i, (order o a).code i < b := by
    intro i
    apply Nat.lt_of_lt_of_le ((order o a).tag.encode i).isLt
    change o.items.length+(o.items.length+a.1.order.tag.bound) ≤ b
    change 2*o.items.length+a.1.order.tag.bound ≤ b at hb
    omega
  exact ⟨hc _,hc _⟩

theorem plus_extent (n : ℕ) (a b : NumericRows) :
    extent n a ≤ extent n (plus n a b) ∧ extent n b ≤ extent n (plus n a b) := by
  simp only [extent,plus]
  omega

theorem compose_extent (n : ℕ) (a b : NumericRows) :
    extent n a ≤ extent n (compose n a b) ∧ extent n b ≤ extent n (compose n a b) := by
  simp only [extent,compose]
  omega

theorem dyadic_extent (n k : ℕ) (a : NumericRows) :
    extent n a ≤ extent n (dyadic n a k) := by
  simp only [extent,dyadic]
  omega

theorem lift_extent (n q : ℕ) (a : NumericRows) :
    extent (n*q) (lift n q a) = q*extent n a := by
  simp only [extent,lift]
  ring

theorem correct_extent (n : ℕ) (a l p h : NumericRows) :
    let b := extent n (correct n a l p h)
    extent n a ≤ b ∧ extent n l ≤ b ∧ extent n p ≤ b ∧ extent n h ≤ b := by
  simp only [correct,extent,plus,compose,identity]
  omega

theorem recurse_extent (n q : ℕ) (a l h b : NumericRows) (k : ℕ) (hq : 0 < q) :
    extent n b ≤ extent (n*q) (recurse (n*q) a l h (lift n q b) k) := by
  apply (Nat.le_mul_of_pos_left _ hq).trans
  rw [← lift_extent]
  unfold recurse
  exact (compose_extent _ _ _).2.trans (correct_extent _ _ _ _ _).2.2.1

end QLDPCEncoding.FastLine.NumericRows
