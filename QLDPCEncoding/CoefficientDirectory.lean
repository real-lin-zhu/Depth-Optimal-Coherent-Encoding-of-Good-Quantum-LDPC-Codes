import QLDPCEncoding.DirectoryCost

namespace QLDPCEncoding.AdditiveFFT.WireOrder

variable {X Y : Type} {n l : ℕ}

theorem local_cost (x : Fin n ≃ X) (y : Fin l ≃ Y) (p : ℕ) (hn : 0 < n) :
    let w := localSpace (numbered x) (numbered y) p
    1 ≤ w.size ∧ w.visits ≤ 100*w.size := by
  obtain ⟨hx,ex⟩ := numbered_cost x
  obtain ⟨hy,ey⟩ := numbered_cost y
  obtain ⟨hz,ez⟩ := masks_cost (Equiv.refl (Fin p))
  have h₁ : empty.size = 0 := rfl
  have h₂ : empty.visits = 1 := rfl
  simp only [localSpace,append_visits,pairs_visits,append_size,pairs_size,
    hx,hy,hz,ex,ey,ez,h₁,h₂,mul_zero]
  have hp : 1 ≤ 2^p := Nat.one_le_two_pow
  have ha := Nat.le_mul_of_pos_right n hp
  have hb := Nat.le_mul_of_pos_right l hp
  have hc := Nat.le_mul_of_pos_left (2^p) hn
  omega

theorem family_nonempty [DecidableEq X] {T : X → Type} (o : WireOrder X)
    (f : ∀ i, WireOrder (T i)) (h : ∀ i, 1 ≤ (f i).size) :
    o.size ≤ (family o f).size := by
  rw [family_size]
  suffices ∀ l : List X, l.length ≤ (l.map fun i => (f i).size).sum from this _
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := h i
    omega

theorem coefficient_cost {U R T : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    (ord : RowOrders U R) (cols : Fin n ≃ T) (a : R → U) (r p : ℕ) (hr : 0 < Fintype.card R) :
    let w := coefficients ord cols a r p
    w.visits ≤ 13+125*w.size := by
  let f := fun s : Active U r =>
    localSpace (numbered ord.rows) (numbered (Suffix.childOrder ord.rows cols a s.val)) p
  have hc (s : Active U r) := local_cost ord.rows (Suffix.childOrder ord.rows cols a s.val) p hr
  have hs := family_nonempty (active ord.vars r) f (fun i => (hc i).1)
  have hv := family_bound (active ord.vars r) f (a := 0) (b := 100)
    (fun i => by rw [zero_add]; exact (hc i).2)
  rw [active_cost,zero_mul] at hv
  change (family (active ord.vars r) f).visits ≤ 13+125*(family (active ord.vars r) f).size
  omega

end QLDPCEncoding.AdditiveFFT.WireOrder
