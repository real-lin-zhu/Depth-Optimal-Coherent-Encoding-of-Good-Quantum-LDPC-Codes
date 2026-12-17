import QLDPCEncoding.SeedReads

namespace QLDPCEncoding.FreeSeed.Arithmetic

variable {X : Type}

def firstPassing (test : X → Counted Bool) : List X → Counted (Option X)
  | [] => ⟨none,1⟩
  | i::l =>
    let t := test i
    if t.value then ⟨some i,t.work+2⟩
    else
      let r := firstPassing test l
      ⟨r.value,t.work+2+r.work⟩

theorem firstPassing_spec (test : X → Counted Bool) (l : List X) (b : ℕ)
    (h : ∀ i, (test i).work ≤ b) :
    (firstPassing test l).value = l.find? (fun i => (test i).value) ∧
      (firstPassing test l).work ≤ 1+l.length*(b+2) := by
  induction l with
  | nil => simp [firstPassing]
  | cons i l ih =>
    have ht := h i
    rw [firstPassing,List.find?_cons,List.length_cons,Nat.succ_mul l.length]
    cases (test i).value <;> simp only [Bool.false_eq_true,↓reduceIte,ih.1,true_and] <;> omega

variable {n : ℕ} (rows : List (List ℕ)) (e : ℕ)

def inverseRead (i : Fin n) :=
  firstPassing (fun j => do
    let k ← productRead rows i j
    unaryEq e k) (List.finRange n)

def inverseCost (n : ℕ) := 1+n*(productCost n+(2*n+1)+2)

theorem inverseRead_spec (i : Fin n) (he : e ≤ n) :
    (inverseRead rows e i).value = indexInverse rows e i ∧
    (inverseRead rows e i).work ≤ inverseCost n := by
  let t := fun j => do
    let k ← productRead rows i j
    unaryEq e k
  have h : ∀ j, (t j).work ≤ productCost n+(2*n+1) := by
    intro j
    unfold t
    rw [Counted.bind_work]
    exact Nat.add_le_add (productRead_spec rows i j).2 ((unaryEq_spec e _).2.trans (by omega))
  obtain ⟨hv,hw⟩ := firstPassing_spec t (List.finRange n) _ h
  rw [List.length_finRange] at hw
  refine ⟨hv.trans ?_,hw⟩
  rw [indexInverse,Fin.find?_eq_find?_finRange]
  congr 1
  funext j
  simp only [t,Counted.bind_value,(productRead_spec _ _ _).1,(unaryEq_spec _ _).1]
  simp [eq_comm]

end QLDPCEncoding.FreeSeed.Arithmetic
