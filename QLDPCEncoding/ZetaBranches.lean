import QLDPCEncoding.ZetaScan
import QLDPCEncoding.UpperCircuit

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    (E : Finset (Finset I)) (h : ClosedBelow E) (r : VisitOrder R) (v : VisitOrder I) (o : VisitOrder E)

/-- Count a fiber visit even for an empty layer. -/
def scanParallel :=
  let a := scanZeta h v o
  let e := (Equiv.prodSumDistrib R (↥E) (E ⊕ Empty)).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib R (↥E) Empty))
  let z := CNOT.embedLayers e.toEmbedding (CNOT.parallelOn r.items a.value)
  (⟨z,a.work+4*((1+r.items.length)*z.length+z.flatten.length)⟩ : Counted _)

omit [Fintype I] [Fintype R] [DecidableEq R] in
theorem scanParallel_eq : (scanParallel E h r v o).value = parallelZetaLayers E h r v o := by
  simp only [scanParallel,scanZeta_eq]
  rfl

def parallelBudget (m n a : ℕ) :=
  zetaBudget m n + 4*((1+a)*(1+2*m)+a*(n+2*(m*n)))

theorem scanParallel_work :
    (scanParallel E h r v o).work ≤ parallelBudget (Fintype.card I) E.card (Fintype.card R) := by
  obtain ⟨A,d,g,he⟩ := parallelZeta E h r v o
  rw [he,← scanParallel_eq] at d g
  let z := (scanParallel E h r v o).value
  have hr : r.items.length = Fintype.card R := (WireOrder.labels r).length
  change (scanZeta h v o).work+4*((1+r.items.length)*z.length+z.flatten.length) ≤ _
  rw [hr]
  unfold z
  rw [d]
  exact Nat.add_le_add (scanZeta_work h v o)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left g _))

theorem parallelBudget_le {m n a : ℕ} (hn : n ≤ 2^m) (ha : a ≤ (1+m)^3) :
    parallelBudget m n a ≤ 2^m*(1+m)^4*100 := by
  have hh : 1 ≤ 2^m := Nat.one_le_two_pow
  unfold parallelBudget zetaBudget
  apply le_trans (b := m*(2^m+2^m*(2*m+7)) +
    8*(2^m+(2^m+2*2^m*m)+(2^m+2*(m*2^m))) +
    4*((1+(1+m)^3)*(2^m+2*2^m*m)+(1+m)^3*(2^m+2*(m*2^m))))
  · have h : 2*m ≤ 2*2^m*m := Nat.mul_le_mul_right _ (by omega)
    gcongr
  · ring_nf
    omega

end QLDPCEncoding.TailEvaluation

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation
variable {I : Type} [Fintype I] [DecidableEq I]
    (E : Finset (Finset I)) (v : VisitOrder I) (o : VisitOrder E) (hd : ClosedBelow (dual E))

def scanUpper :=
  let r := dualOrder E o
  let a := scanZeta hd v r
  let f := flip E
  let b := BorrowedReadout.transposeRows r r a.value
  let w := BorrowedReadout.Bank (dual E) (dual E) Empty
  let i : E ↪ Finset I := ⟨Subtype.val,Subtype.val_injective⟩
  let z := CNOT.embedLayers (CleanAddition.padPlacement i)
    (CNOT.embedLayers (f.sumCongr (f.sumCongr (Equiv.refl w))).toEmbedding b)
  (⟨z,a.work+12*(1+z.length+z.flatten.length)⟩ : Counted _)

theorem scanUpper_eq : (scanUpper E v o hd).value = upperLayers E v o hd := by
  simp only [scanUpper,scanZeta_eq]
  rfl

theorem scanUpper_work :
    (scanUpper E v o hd).work ≤ 2^Fintype.card I*(1+Fintype.card I)^2*300 := by
  let m := Fintype.card I
  have he : E.card ≤ 2^m := by simpa [m] using Finset.card_le_univ E
  have hu : (dual E).card ≤ 2^m := by simpa [m] using Finset.card_le_univ (dual E)
  obtain ⟨A,d,g,_,ha⟩ := upperCircuit E v o hd
  rw [ha,← scanUpper_eq] at d g
  let z := (scanUpper E v o hd).value
  change (scanZeta hd v (dualOrder E o)).work+12*(1+z.length+z.flatten.length) ≤ 2^m*(1+m)^2*300
  unfold z
  rw [d]
  apply (Nat.add_le_add (scanZeta_work hd v (dualOrder E o))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left g _))).trans
  change zetaBudget m (dual E).card + 12*(1+(4*(1+2*m)+4)+
    (4*(E.card+2*(m*E.card))+4*E.card)) ≤ _
  unfold zetaBudget
  have hh : 1 ≤ 2^m := Nat.one_le_two_pow
  have h : 2*m ≤ 2*2^m*m := Nat.mul_le_mul_right _ (by omega)
  apply le_trans (b := m*(2^m+2^m*(2*m+7)) +
    8*(2^m+(2^m+2*2^m*m)+(2^m+2*(m*2^m))) +
    12*(2^m+(4*(2^m+2*2^m*m)+4*2^m)+(4*(2^m+2*(m*2^m))+4*2^m)))
  · have : 4 ≤ 4*2^m := by omega
    gcongr
  · ring_nf
    omega

end QLDPCEncoding.TailProjection
