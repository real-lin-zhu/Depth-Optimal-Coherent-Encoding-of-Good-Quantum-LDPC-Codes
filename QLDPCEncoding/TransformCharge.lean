import QLDPCEncoding.OrderedCoordinates

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    {E : Finset (Finset I)} {m k : ℕ}

/-- The fast forest has its own charge. This counter covers the other
coordinate transforms on the two sides of the rank product. -/
def TailPlan.coordinateWork (p : TailPlan E k) (v : Fin m ≃ I) (o : VisitOrder E) :=
  match p with
  | .low _ _ => if 64 ≤ Nat.clog 2 (m+2) then 0 else (scanSmall v E o).work
  | .high hd _ => (scanUpper E (WireOrder.numbered v).toVisitOrder o hd).work

def TailPlan.transformWork (p : TailPlan E k) (v : Fin m ≃ I) (o : VisitOrder E)
    (r : VisitOrder R) :=
  let u := (WireOrder.numbered (cardOrder v)).toVisitOrder
  match p with
  | .low h _ => (scanParallel E h r u o).work
  | .high h _ => (scanParallel (dual E) h r u (dualOrder E o)).work

theorem TailPlan.transformBound (p : TailPlan E k) (v : Fin m ≃ I)
    (o : VisitOrder E) (r : VisitOrder R) (ha : Fintype.card R ≤ (1+m)^3) :
    p.transformWork v o r ≤ 2^m*(1+m)^4*100 := by
  have hi : Fintype.card I = m := (Fintype.card_congr v.symm).trans (Fintype.card_fin _)
  have aux (F : Finset (Finset I)) (h : ClosedBelow F) (a : VisitOrder F) :
      (scanParallel F h r (WireOrder.numbered (cardOrder v)).toVisitOrder a).work ≤
      2^m*(1+m)^4*100 := by
    apply (scanParallel_work _ _ _ _ _).trans
    rw [hi]
    exact parallelBudget_le (by simpa [hi] using Finset.card_le_univ F) ha
  cases p <;> apply aux

theorem TailPlan.coordinateBound (p : TailPlan E k) (v : Fin m ≃ I) :
    p.coordinateWork v (supportOrder v E) +
      p.other.coordinateWork v (supportOrder v (dual E)) ≤ 2^m*(1+m)^2*400 := by
  have hi : Fintype.card I = m := (Fintype.card_congr v.symm).trans (Fintype.card_fin _)
  have low (F : Finset (Finset I)) :
      (if 64 ≤ Nat.clog 2 (m+2) then 0 else (scanSmall v F (supportOrder v F)).work) ≤
        2^m*(1+m)^2*100 := by
    split
    · exact Nat.zero_le _
    · exact scanSmall_work _ _
  have high (F : Finset (Finset I)) (h : ClosedBelow (dual F)) :
      (scanUpper F (WireOrder.numbered v).toVisitOrder (supportOrder v F) h).work ≤
        2^m*(1+m)^2*300 := by
    simpa only [hi] using scanUpper_work F (WireOrder.numbered v).toVisitOrder (supportOrder v F) h
  cases p with
  | low h _ =>
    simp only [coordinateWork,other]
    exact (Nat.add_le_add (low E) (high (dual E) _)).trans_eq (by ring)
  | high h _ =>
    simp only [coordinateWork,other]
    exact (Nat.add_le_add (high E h) (low (dual E))).trans_eq (by ring)

def transformCharge (m : ℕ) := 2^m*(1+m)^4*1000

theorem TailPlan.transformCharge_covers (p : TailPlan E k) (v : Fin m ≃ I)
    (r : VisitOrder R) (ha : Fintype.card R ≤ (1+m)^3) :
    p.coordinateWork v (supportOrder v E) + p.other.coordinateWork v (supportOrder v (dual E)) +
      p.transformWork v (supportOrder v E) r ≤ 2^m*(1+m)^4*500 := by
  apply (Nat.add_le_add (p.coordinateBound v) (p.transformBound v _ r ha)).trans
  have hs : (1+m)^2 ≤ (1+m)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact (Nat.add_le_add (Nat.mul_le_mul_right 400 (Nat.mul_le_mul_left (2^m) hs))
    le_rfl).trans_eq (by ring)

theorem twoTransformCalls {F : Finset (Finset I)} {j : ℕ} (p : TailPlan E k) (q : TailPlan F j)
    (v : Fin m ≃ I) (r : VisitOrder R) (ha : Fintype.card R ≤ (1+m)^3) :
    p.coordinateWork v (supportOrder v E) + p.other.coordinateWork v (supportOrder v (dual E)) +
      p.transformWork v (supportOrder v E) r +
    (q.coordinateWork v (supportOrder v F) + q.other.coordinateWork v (supportOrder v (dual F)) +
      q.transformWork v (supportOrder v F) r) ≤ transformCharge m :=
  (Nat.add_le_add (p.transformCharge_covers v r ha)
    (q.transformCharge_covers v r ha)).trans_eq (by unfold transformCharge; ring)

end QLDPCEncoding.TailProjection
