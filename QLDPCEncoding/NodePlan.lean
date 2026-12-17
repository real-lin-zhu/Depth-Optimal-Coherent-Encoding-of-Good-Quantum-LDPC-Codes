import QLDPCEncoding.DegreeOrder
import QLDPCEncoding.ClassPlan

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
  {k m L : ℕ} {D : ℝ}

abbrev Groups (P U : Type) [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    (k m L : ℕ) (D : ℝ) :=
  ∀ i : Degree P k, ClassPlan U (DegreeRow P k i) m L (k-i.val) D

def groupVolume (U : Type) [Fintype U] (k : ℕ) (i : Degree P k) :=
  2^Fintype.card U * Fintype.card (DegreeRow P k i)

omit [DecidableEq U] in
theorem totalGroupVolume (P U : Type) [Fintype P] [Fintype U] [DecidableEq P] (k : ℕ) :
    ∑ i : Degree P k, groupVolume U k i ≤ 2^(Fintype.card U + Fintype.card P) := by
  have h := Fintype.card_le_of_injective (rowAddress (P := P) (U := U) k)
    (rowAddress k).injective
  unfold RowOutput at h
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_finset,Fintype.card_finset] at h
  rw [pow_add]
  apply le_trans _ h
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [Fintype.card_prod,Fintype.card_finset,mul_comm]; rfl)

def continuing (Q : Groups P U k m L D) :=
  ∑ i, (Q i).request.recursiveVolume

def terminal (Q : Groups P U k m L D) :=
  ∑ i, (Q i).request.directVolume

/-- The outputs consumed by recombination partition into the next
recursive level and leaves reserved until final reversal. -/
theorem classify (Q : Groups P U k m L D) :
    Fintype.card (Σ i, (Q i).request.bank.carrier) = continuing Q + terminal Q := by
  rw [Fintype.card_sigma,continuing,terminal,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases (Q i).request with
  | leaf =>
    change Fintype.card (DegreeRow P k i × Finset U) =
      0 + 2 ^ Fintype.card U * Fintype.card (DegreeRow P k i)
    rw [Fintype.card_prod,Fintype.card_finset,zero_add,mul_comm]
  | more s => rfl

theorem nodeVolumes (Q : Groups P U k m L D) (hδ : 0 ≤ 1-2*(D/(16*m))) :
    (continuing Q : ℝ) ≤ (1-2*(D/(16*m))) * (2:ℝ)^(Fintype.card U + Fintype.card P) ∧
    terminal Q ≤ (Fintype.card P+1) * (2^Fintype.card U * m^3) := by
  constructor
  · have ht : (∑ i : Degree P k, (groupVolume U k i : ℝ)) ≤
        (2:ℝ)^(Fintype.card U + Fintype.card P) := by
      exact_mod_cast totalGroupVolume P U k
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hδ)
    rw [continuing,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i _ => by simpa only [groupVolume,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat] using (Q i).live
  · apply (sum_le_sum (s := univ) fun i _ => (Q i).leaves).trans
    rw [sum_const,card_univ,smul_eq_mul]
    apply Nat.mul_le_mul_right
    simp [Degree]

def groupInputs (Q : Groups P U k m L D) :=
  childData (P := P) (U := U) (X := fun i => (Q i).request.bank.carrier)
    k (fun i => (Q i).request.result)

/-- One parent combine from the actual class circuits. The input banks
remain intact. All temporary field arrays are available for reuse. -/
theorem combineNode (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (Q : Groups P U k m L D) :
    let V := 2^(Fintype.card U + Fintype.card P)
    ∃ (G : Bits (Σ i, (Q i).request.bank.carrier) →ₗ[Bit] Bits (Finset (P ⊕ U)))
      (A : CleanAddition G (Σ i, (Q i).scratch.carrier)),
      G.comp (groupInputs Q) = eval (P ⊕ U) k ∧
      A.layers.length = 2*(L*(L+1))+5 + 2*Fintype.card P ∧
      A.layers.flatten.length ≤ (8*L*(L+1)+4+2*Fintype.card P)*V ∧
      Fintype.card (Σ i, (Q i).scratch.carrier) ≤ 4*V ∧
      A.layers = returnRows k po vo (fun i => (Q i).B) (2*(L*(L+1))+5) := by
  intro V
  obtain ⟨G,A,he,hd,hg,ha⟩ := nodeReturn (P := P) (U := U)
    (X := fun i => (Q i).request.bank.carrier) (V := fun i => (Q i).scratch.carrier)
    k po vo (fun i => (Q i).request.result) (fun i => (Q i).G) (fun i => (Q i).B)
    (fun i => (Q i).correct) (2*(L*(L+1))+5) (fun i => (Q i).depth)
  have ht := totalGroupVolume P U k
  refine ⟨G,A,he,hd,?_,?_,ha⟩
  · apply hg.trans
    rw [add_mul,mul_assoc 2 (Fintype.card P)]
    apply Nat.add_le_add_right
    apply le_trans _ (Nat.mul_le_mul_left _ ht)
    rw [mul_sum]
    exact sum_le_sum fun i _ => (Q i).gates
  · rw [Fintype.card_sigma]
    apply le_trans _ (Nat.mul_le_mul_left _ ht)
    rw [mul_sum]
    exact sum_le_sum fun i _ => (Q i).space

def rowOrders {n d : ℕ} (prefixOrder : Fin n ≃ P) (vars : Fin d ≃ U)
    (i : Degree P k) : RowOrders U (DegreeRow P k i) :=
  ⟨cardOrder vars,cardOrder (degreeOrder prefixOrder i.val)⟩

/-- Split all nonnegative degree classes under the path invariant E.7. -/
theorem planNode (P U : Type) [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    {n d : ℕ} (prefixOrder : Fin n ≃ P) (vars : Fin d ≃ U)
    (k m L : ℕ) (D : ℝ) (hp : Fintype.card P = 10*L)
    (hu : 1 < Fintype.card U) (hum : Fintype.card U ≤ m)
    (hm : m ≤ 2^L) (hd : 8 ≤ D)
    (hgap : (k : ℝ) ≤ (Fintype.card U : ℝ)/2 - D/2) :
    ∃ Q : Groups P U k m L D, ∀ i, (Q i).order = rowOrders prefixOrder vars i := by
  have h (i : Degree P k) : ∃ c : ClassPlan U (DegreeRow P k i) m L (k-i.val) D,
      c.order = rowOrders prefixOrder vars i := by
    refine planClass U _ _ m L (k-i.val) D hu hum ?_ hm hd ?_
    · have h := Fintype.card_le_of_injective (fun s : DegreeRow P k i => s.val) Subtype.val_injective
      rw [Fintype.card_finset] at h
      exact h.trans_eq (congrArg (fun t => 2^t) hp)
    · exact (Nat.cast_le.mpr (Nat.sub_le k i.val)).trans hgap
  choose Q hQ using h
  exact ⟨Q,hQ⟩

end
end QLDPCEncoding.AdditiveFFT
