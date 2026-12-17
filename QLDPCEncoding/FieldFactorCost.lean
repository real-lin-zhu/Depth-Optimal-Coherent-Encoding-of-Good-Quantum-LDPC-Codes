import QLDPCEncoding.FieldConstants

namespace QLDPCEncoding.AdditiveFFT.BinaryField
variable {s : ℕ} (u : Word s)

/-- Upper charge for constructing the multiplication matrix and applying
it to a vector. The matrix is stored once before the row dot products. -/
def productCost (s : ℕ) := s*(s*(s*(4*s+1))+s) + s*(4*s+1)

def product (x y : Bits (Fin s)) : Counted (Bits (Fin s)) :=
  let A := multiplier u x
  ⟨freeze (A.mulVec y),productCost s⟩

theorem product_value (x y : Bits (Fin s)) :
    (product u x y).value = multiply u x y := by
  simp [product,multiplier_run]

def vanishTable : List (Bits (Fin s)) → Bits (Fin s) → Counted (Bits (Fin s))
  | [], x => pure x
  | b::l, x => do
    let y ← vanishTable l x
    let z ← vanishTable l b
    let yy ← product u y y
    let zy ← product u z y
    (⟨freeze (yy+zy),4*s⟩ : Counted _)

theorem vanishTable_spec (l : List (Bits (Fin s))) (x : Bits (Fin s)) :
    (vanishTable u l x).value = evalVanish u l x ∧
    (vanishTable u l x).work + (2*productCost s+4*s) =
      2^l.length*(2*productCost s+4*s) := by
  induction l generalizing x with
  | nil => simp [vanishTable,evalVanish]
  | cons b l ih =>
    obtain ⟨hx,hxw⟩ := ih x
    obtain ⟨hb,hbw⟩ := ih b
    simp only [vanishTable,Counted.bind_value,Counted.bind_work,product_value,hx,hb,
      evalVanish,List.length_cons,pow_succ]
    unfold product
    dsimp only
    constructor
    · simp
    · rw [mul_right_comm]; omega

def powerTable (hs : 0 < s) (x : Bits (Fin s)) : ℕ → Counted (Bits (Fin s))
  | 0 => ⟨freeze (Pi.single ⟨0,hs⟩ 1),s⟩
  | n+1 => do
    let y ← powerTable hs x n
    product u y x

theorem powerTable_spec (hs : 0 < s) (x : Bits (Fin s)) (n : ℕ) :
    (powerTable u hs x n).value = vectorPower u hs x n ∧
    (powerTable u hs x n).work = s+n*productCost s := by
  induction n with
  | zero => simp [powerTable,vectorPower]
  | succ n ih =>
    simp only [powerTable,Counted.bind_value,Counted.bind_work,product_value,ih.1,ih.2,
      vectorPower,freeze_eq,Nat.succ_mul]
    simp [product,add_assoc]

def constants (hs : 0 < s) (l : List (Bits (Fin s))) (b x : Bits (Fin s)) := do
  let y ← vanishTable u l x
  let z ← vanishTable u l b
  let v ← powerTable u hs z (2^s-2)
  let c ← product u y v
  columns u c

theorem constants_value (hs : 0 < s) (l : List (Bits (Fin s))) (b x : Bits (Fin s)) :
    (constants u hs l b x).value = (List.finRange s).map fun i =>
      Vector.ofFn (fun j => multiplier u (evalFactor u hs l b x) j i) := by
  simp only [constants,Counted.bind_value,product_value,(vanishTable_spec _ _ _).1,
    (powerTable_spec _ _ _ _).1,columns_value,evalFactor,freeze_eq]

theorem constants_work (hs : 0 < s) (l : List (Bits (Fin s))) (b x : Bits (Fin s))
    (hl : l.length ≤ s) :
    (constants u hs l b x).work ≤
      2*2^s*(2*productCost s+4*s) + s + (2^s+2)*productCost s := by
  have hv (w : Bits (Fin s)) :
      (vanishTable u l w).work ≤ 2^s*(2*productCost s+4*s) :=
    (Nat.le_add_right _ _).trans ((vanishTable_spec u l w).2.le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)))
  have hc (w : Bits (Fin s)) : (columns u w).work ≤ productCost s :=
    (columns_work _ _).trans (Nat.le_add_right _ _)
  simp only [constants,Counted.bind_work,(powerTable_spec _ _ _ _).2]
  have hp (y v : Bits (Fin s)) : (product u y v).work = productCost s := rfl
  simp only [hp]
  apply le_trans (Nat.add_le_add (hv x) (Nat.add_le_add (hv b)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
      (Nat.add_le_add_left (hc _) _))))
  ring_nf
  exact le_rfl

end QLDPCEncoding.AdditiveFFT.BinaryField
