import QLDPCEncoding.ButterflyCost
import QLDPCEncoding.FieldLayers
import QLDPCEncoding.FieldSearchCost

namespace QLDPCEncoding.AdditiveFFT.BinaryField
variable {s : ℕ} [NeZero s] {B : Type}

/-- Compute the actual gates while counting the polynomial arithmetic
in every diagonal test. Coordinate routing is costed separately. -/
def assembleFFT (u : Word s) (hs : 0 < s) :
    (l : List (Coordinates s)) → {B : Type} → List B → (B → Coordinates s) →
      Counted (List (List (CNOT (ArrayWire B (fieldList l) (Fin s)))))
  | [], _, _, _ => pure []
  | b::l, _B, bs, a => do
    let A ← buildTop u hs l b (bs ×ˢ paths l) (fun p => a p.1)
    let D ← assembleFFT u hs l (bs ×ˢ [false,true])
      (fun p => freeze (a p.1 + if p.2 then b else 0))
    return CNOT.embedLayers (topSlot b l) A ++ CNOT.embedLayers (childSlot b l) D

omit [NeZero s] in
theorem paths_length (l : List (Coordinates s)) : (paths l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change ([false,true] ×ˢ paths l).length = 2^(l.length+1)
    rw [List.length_product,ih,pow_succ,Nat.mul_comm]
    rfl

variable (u : Word s) (hs : 0 < s)

theorem assembleFFT_eq (l : List (Coordinates s)) (bs : List B) (a : B → Coordinates s) :
    (assembleFFT u hs l bs a).value = fftLayers u hs l bs a := by
  induction l generalizing B with
  | nil => rfl
  | cons b l ih =>
    simp only [assembleFFT,Counted.bind_value,Counted.pure_value,buildTop_eq,ih,fftLayers]

theorem assembleFFT_work (l : List (Coordinates s)) (bs : List B) (a : B → Coordinates s)
    (hl : l.length ≤ s) :
    (assembleFFT u hs l bs a).work ≤
      l.length * s * (bs.length * 2^l.length * s * matrixBudget s) := by
  induction l generalizing B with
  | nil => simp [assembleFFT]
  | cons b l ih =>
    rw [List.length_cons] at hl
    simp only [assembleFFT,Counted.bind_work,Counted.pure_work,Nat.add_zero]
    refine (Nat.add_le_add (buildTop_work u hs l b _ _ (by omega)) (ih _ _ (by omega))).trans ?_
    rw [List.length_product,List.length_product,paths_length,List.length_cons (a := b),pow_succ]
    change s * (bs.length * 2^l.length * s * matrixBudget s) +
      l.length * s * (bs.length * 2 * 2^l.length * s * matrixBudget s) ≤ _
    apply le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _)
    exact le_of_eq (by ring)

def assembleField (s b : ℕ) [NeZero s] :=
  assembleFFT (modulus s) (Nat.pos_of_ne_zero (NeZero.ne s)) (standard s)
    (List.finRange b) (fun _ => 0)

theorem assembleField_spec (b : ℕ) :
    (assembleField s b).value = fieldLayers s b ∧
    (assembleField s b).work ≤ s*s*(b*2^s*s*matrixBudget s) := by
  refine ⟨assembleFFT_eq _ _ _ _ _,?_⟩
  unfold assembleField
  have h : (standard s).length = s := by simp [standard]
  exact (assembleFFT_work _ _ _ _ _ h.le).trans_eq (by rw [h,List.length_finRange])

/-- Share the modulus search across the entire batch. -/
def generateField (s b : ℕ) [NeZero s] := do
  let f ← runSearch s
  assembleFFT (f.getD ∅) (Nat.pos_of_ne_zero (NeZero.ne s)) (standard s)
    (List.finRange b) (fun _ => 0)

theorem generateField_eq (b : ℕ) :
    (generateField s b).value = fieldLayers s b := by
  rw [generateField,Counted.bind_value,runSearch_eq]
  exact (assembleField_spec b).1

def arithmeticBound (n b : ℕ) :=
  bound n n + n*n*(b*n*n*(2*n*(2*productCost n+4*n) + n + (n+2)*productCost n))

/-- Polynomial in the number of group variables and linear in the
batch size, including the case of no symbols. -/
theorem generateField_work (b : ℕ) {v : ℕ} (hv : 2^s ≤ 2*v) :
    (generateField s b).work ≤ arithmeticBound (2*v) b := by
  rw [generateField,Counted.bind_work,runSearch_eq]
  apply Nat.add_le_add (search_polynomial hv)
  apply (assembleField_spec b).2.trans
  have hs' : s ≤ 2*v := Nat.lt_two_pow_self.le.trans hv
  unfold matrixBudget productCost
  gcongr

end QLDPCEncoding.AdditiveFFT.BinaryField
