import QLDPCEncoding.CorrectionRows

namespace QLDPCEncoding.FastLine
open TailProjection BorrowedReadout DegreeCorrection
variable {I W : Type}

def repeatPair (ls : List (List (CNOT (Bank I I W)))) (n : ℕ) :=
  (List.replicate n (CNOT.embedLayers flipBank.toEmbedding ls ++ ls)).flatten

variable [Fintype I] [DecidableEq I] {T : Endomorphism I}

omit [Fintype I] in
theorem repeatPair_eq [DecidableEq W] (A : CleanAddition T W) (n : ℕ) :
    repeatPair A.layers n = rounds A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,← ih]
    unfold repeatPair
    rw [show n+1 = n+1 from rfl,List.replicate_add,List.flatten_append,List.replicate_one,
      List.flatten_singleton]
    rfl

def dyadicRows (o : VisitOrder I) (a : TailImage I) (k : ℕ) : TailImage I :=
  let r := AdditiveFFT.WireOrder.labels o
  ⟨AdditiveFFT.Bank.ordered (r.append (r.append a.1.order)),orderedCircuit o o (repeatPair a.2 (2^k))⟩

theorem Issued.power {a : TailImage I} {u : Cost} (ha : Issued a T u)
    (o : VisitOrder I) (k : ℕ) :
    Issued (dyadicRows o a k) (T ^ (2^(k+1)-1 : ℕ)) (u.power (Fintype.card I) (2^(k+1))) := by
  obtain ⟨A,hl,hg,hd,hw⟩ := ha
  let F := rounds A (2^k)
  obtain ⟨valid,g,d⟩ := roundResources A (2^k)
  obtain ⟨hv,hc,ht,hr⟩ := orderedCircuit_spec o o F valid
  have runA (x y : Bits I) :
      CNOT.run (orderedCircuit o o F).flatten (additionWord x y 0) =
        additionWord x (y + (T ^ (2 ^ (k+1) - 1 : ℕ)) x) 0 := by
    rw [hr,run,inject,show F = rounds A (2^k) from rfl,roundRun,← pow_succ']
    change additionWord x (y + (((bankRound T).toLinearMap ^ (2 ^ (k+1) : ℕ)) (x,0)).2) 0 = _
    rw [dyadic_readout]
  let B : CleanAddition (T ^ (2^(k+1)-1 : ℕ)) (Bank I I a.1.carrier) :=
    ⟨orderedCircuit o o F,hv,runA⟩
  refine ⟨B,?_,?_,?_,?_⟩
  · simp only [dyadicRows,hl,repeatPair_eq]; rfl
  · change (orderedCircuit o o F).flatten.length ≤ _
    rw [hc,show F = rounds A (2^k) from rfl,g,← pow_succ']
    simp only [Cost.power]
    have := Nat.mul_le_mul_left (2^(k+1)) hg
    omega
  · change (orderedCircuit o o F).length ≤ _
    rw [ht,show F = rounds A (2^k) from rfl,d,← pow_succ']
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)) _
  · change Fintype.card (Bank I I a.1.carrier) ≤ _
    simp only [Bank,AdditionWires,Fintype.card_sum]
    exact Nat.add_le_add_left (Nat.add_le_add_left hw _) _

end QLDPCEncoding.FastLine
