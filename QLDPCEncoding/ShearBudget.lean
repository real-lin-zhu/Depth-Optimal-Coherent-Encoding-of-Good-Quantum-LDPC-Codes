import QLDPCEncoding.PlacedCost

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

    {N : ℕ} (dest : Face A A G ≃ Fin N) (w : ℕ)

variable [Nonempty A]

theorem shearCost_le (right : Bool) {ls} (hl : D.shear s rows labels go gen c right = some ls)
    (hw : Nat.clog 2 (ls.flatten.length + Fintype.card (Face A A G)) ≤ w) :
    slots c ≤ Fintype.card (Face A A G) ∧
    D.shearCost s rows labels go gen c w right ≤ 64*Fintype.card A*
      (1+Fintype.card (Face A A G)+ls.flatten.length+ls.length+visits c)*(1+w)^2 := by
  let e := (Equiv.refl A).prodCongr (D.wires s G)
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  let l := cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go))
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  cases right <;> simp only [shear,shearCost,Bool.false_eq_true,↓reduceIte] at hl ⊢
  · exact placed_cost labels l r (e.trans (exchange A G)) (D.loadRows s rows labels go gen false) c hl w hw
  · exact placed_cost labels l r e (D.loadRows s rows labels go gen true) (relabelRows f c) hl w hw

private theorem lengths {W : Type} (a b c d : List (List (CNOT W))) :
    let ls := CNOT.transposeLayers a ++ (CNOT.transposeLayers c ++ (b ++ d))
    a.flatten.length+b.flatten.length ≤ ls.flatten.length ∧
      a.length+b.length ≤ ls.length := by
  simp only [List.flatten_append,List.length_append,CNOT.transposeLayers_depth,
    CNOT.transposeLayers_gateCount]
  omega

variable {J : Matrix I A Bit} (E : PivotPattern flip J) (q : E.Split)
    (u : LocalPlan D.localChange⁻¹) (v : LocalPlan E.localChange)
    (x z : TailImage (I × G))

def routingBound (n a gates depth width dir : ℕ) :=
  2*(64*a*(1+n+gates+depth+dir)*(1+width)^2)+(1+depth+gates)*(12*width+12)

set_option maxHeartbeats 140000 in
theorem routingBound_spec {ls}
    (hl : D.faceSchedule E s q u v rows labels go gen x z = some ls)
    (hw : Nat.clog 2 (ls.flatten.length+Fintype.card (Face A A G)) ≤ w)
    (f : ℕ → ℕ) (mono : Monotone f) (hx : visits x ≤ f (slots x)) (hz : visits z ≤ f (slots z)) :
    let n := Fintype.card (Face A A G)
    D.shearCost s rows labels go gen x w false +
      E.shearCost q rows labels go (fun i => (gen i)⁻¹) z w true +
      (1+ls.length+ls.flatten.length)*(12*w+12) ≤
      routingBound n (Fintype.card A) ls.flatten.length ls.length w (f n) := by
  intro n
  unfold faceSchedule at hl
  obtain ⟨a,ha,hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨b,hb,hl⟩ := Option.bind_eq_some_iff.mp hl
  have he : a.flatten.length+b.flatten.length ≤ ls.flatten.length ∧
      a.length+b.length ≤ ls.length := by
    cases hl
    exact lengths a b _ _
  have aux (len : ℕ) (h : len ≤ ls.flatten.length) : Nat.clog 2 (len+n) ≤ w :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right h _).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) hw)))
  obtain ⟨sa,ca⟩ := D.shearCost_le s rows labels go gen x w false ha (aux _ ((Nat.le_add_right _ _).trans he.1))
  obtain ⟨sb,cb⟩ := E.shearCost_le q rows labels go _ z w true hb (aux _ ((Nat.le_add_left _ _).trans he.1))
  have hu : visits x ≤ f n := hx.trans (mono sa)
  have hv : visits z ≤ f n := hz.trans (mono sb)
  unfold routingBound
  rw [two_mul]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply ca.trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left ((Nat.le_add_right _ _).trans he.1) _)
      ((Nat.le_add_right _ _).trans he.2)) hu))
  · apply cb.trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left ((Nat.le_add_left _ _).trans he.1) _)
      ((Nat.le_add_left _ _).trans he.2)) hv))

end QLDPCEncoding.PivotPattern
