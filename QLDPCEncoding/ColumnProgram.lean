import QLDPCEncoding.ColumnRequests

namespace QLDPCEncoding.InverseListing

variable {r n d m : ℕ} {I G J : Type} [Group G] [DecidableEq G] [DecidableEq I]
    (jo : Fin d ≃ J) (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (a : Arithmetic G) (place : J → Finset (Fin m) → Counted (I × G))
    (ts : List (TranslationTerm I I G))

/-- Materialize each power, generate the relative addresses, sort and
route the bits, then apply one subset transform to each input table. -/
def constants (q w : ℕ) : Counted (Option (J → J → Bits (Finset (Fin m)))) := do
  let data ← measuredColumns a order rows ts m (periods r q)
  let keys ← requests jo order rows a place
  let result ← gatherBits w data (fun i => keys[i])
  match result with
  | none => pure none
  | some v => some <$> transform jo v

def constantsBudget (w n r d m t b : ℕ) :=
  n*(1+m)^3*(1+4*(1+t*(32*(3*m+1+1)^2+2*b+5))) +
    (d*d*2^m*(4*b+8)+prepareBudget w d m (r*n))

theorem constants_spec {K : Type} (layout : J × K ≃ I × G) (e : Finset (Fin m) ≃ K)
    (h : ∀ j s, (place j s).value = layout (j,e s) ∧ (place j s).work ≤ a.limit+2)
    (q w : ℕ) (pr : 0 < r) (pq : 0 < q) (hr : r ≤ m) (hq : q ≤ m)
    (hn : n = r*(2^m*q)) :
    let z := constants jo order rows a place ts q w
    z.value = some (grouped jo layout e order rows (columns order rows ts (periods r q)).value) ∧
    z.work ≤ constantsBudget w n r d m ts.length a.limit := by
  obtain ⟨he,hw⟩ := requests_spec jo order rows a place layout e h
  have hc := (measuredColumns_spec a order rows ts m (periods r q)).1
  have hb := measuredColumns_bound a order rows ts pr pq hr hq hn
  have hp := prepare_spec jo layout e order rows (columns order rows ts (periods r q)).value w
  unfold constants
  dsimp only [Counted.bind_value,Counted.bind_work]
  rw [hc,he]
  exact ⟨hp.1,Nat.add_le_add hb (Nat.add_le_add hw hp.2)⟩

theorem constantsBudget_le {r q m : ℕ} (t b : ℕ) (hr : r ≤ m) (hq : q ≤ m) :
    constantsBudget (columnWidth r q m) (r*(2^m*q)) r (r*q) m t b ≤
      (2^m*q)*(1+m)^5*((1+4*(1+t*(32*(3*m+1+1)^2+2*b+5)))+(4*b+8)+1000) := by
  let g := 2^m*q
  let l := 1+m
  have hl : 1 ≤ l := Nat.le_add_right _ _
  have h₁ : r*g*l^3 ≤ g*l^5 := by
    rw [mul_comm r, mul_assoc]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_right (l^3) (hr.trans (Nat.le_add_left _ _))).trans
      ((show l*l^3 = l^4 by ring).le.trans (Nat.pow_le_pow_right hl (by decide)))
  have h₂ : r*q*(r*q)*2^m ≤ g*l^5 := by
    have hu : m ≤ l := Nat.le_add_left _ _
    rw [show r*q*(r*q)*2^m = g*r*r*q by unfold g;ring]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left g (hr.trans hu))
      (hr.trans hu)) (hq.trans hu)).trans
    rw [show g*l*l*l = g*l^3 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by decide))
  unfold constantsBudget
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.add_le_add
    (Nat.mul_le_mul_right _ h₂) (columnBudget_le hr hq))).trans_eq (by unfold g l; ring)

end QLDPCEncoding.InverseListing
