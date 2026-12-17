import QLDPCEncoding.AddressOps

namespace QLDPCEncoding.FreeSeed.Arithmetic

variable {X : Type}

/-- Consume a unary offset. A skipped record is charged at its
reserved width, including the length marker. -/
def unaryRead (width : ℕ) : ℕ → List X → Counted (Option X)
  | _, [] => ⟨none,1⟩
  | 0, x::_ => ⟨some x,width+1⟩
  | i+1, _::l =>
    let t := unaryRead width i l
    ⟨t.value,width+2+t.work⟩

theorem unaryRead_spec (w i : ℕ) (l : List X) :
    (unaryRead w i l).value = l[i]? ∧
    (unaryRead w i l).work ≤ (i+1)*(w+2) := by
  induction i generalizing l with
  | zero => cases l <;> simp [unaryRead] <;> omega
  | succ i ih =>
    rw [Nat.succ_mul (i+1)]
    cases l with
    | nil => simp [unaryRead]; omega
    | cons x l =>
      rw [unaryRead]
      exact ⟨(ih l).1,(Nat.add_le_add_left (ih l).2 _).trans_eq (Nat.add_comm _ _)⟩

def unaryEq : ℕ → ℕ → Counted Bool
  | 0,0 => ⟨true,1⟩
  | 0,_+1 | _+1,0 => ⟨false,1⟩
  | i+1,j+1 =>
    let t := unaryEq i j
    ⟨t.value,t.work+2⟩

theorem unaryEq_spec (i j : ℕ) :
    (unaryEq i j).value = decide (i = j) ∧ (unaryEq i j).work ≤ 2*i+1 := by
  induction i generalizing j with
  | zero => cases j <;> simp [unaryEq]
  | succ i ih =>
    cases j with
    | zero => simp [unaryEq]
    | succ j =>
      have h := ih j
      simp only [unaryEq,h.1,Nat.succ.injEq]
      exact ⟨trivial,by omega⟩

theorem locate_bound (x : Record) (xs : List Record) : (locate x xs).value ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [locate]
    split
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right ih 1

def FitsRows (n : ℕ) (rows : List (List ℕ)) :=
  rows.length = n ∧ ∀ r ∈ rows, r.length = n ∧ ∀ k ∈ r, k ≤ n

theorem table_fits (s : ℕ) (xs : List Record) : FitsRows xs.length (table s xs).value := by
  simp only [FitsRows,table,Counted.scan_value,List.length_map]
  refine ⟨trivial,?_⟩
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  refine ⟨List.length_map _,?_⟩
  intro k hk
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hk
  exact locate_bound _ _

theorem fromLevel_fits {gs : List Fixed} {e : Fixed} {t : ℕ} {z}
    (h : fromLevel gs e t = some z) : FitsRows z.value.1.length z.value.2 := by
  unfold fromLevel at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  unfold buildTable at ha
  obtain ⟨b,hb,ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  cases h
  exact table_fits (t+2) b.value

variable {n : ℕ} (rows : List (List ℕ))

def productCost (n : ℕ) := n*(n*(n+1)+2) + n*(n+1+2)

def productRead (i j : Fin n) : Counted ℕ := do
  let row ← unaryRead (n*(n+1)) i.val rows
  let v ← unaryRead (n+1) j.val (row.getD [])
  return v.getD 0

theorem productRead_spec (i j : Fin n) :
    (productRead rows i j).value = indexProduct rows i.val j.val ∧
    (productRead rows i j).work ≤ productCost n := by
  simp only [productRead,Counted.bind_value,Counted.bind_work,Counted.pure_value,Counted.pure_work,
    Nat.add_zero,(unaryRead_spec _ _ _).1]
  exact ⟨rfl,Nat.add_le_add ((unaryRead_spec _ _ _).2.trans (Nat.mul_le_mul_right _ i.isLt))
    ((unaryRead_spec _ _ _).2.trans (Nat.mul_le_mul_right _ j.isLt))⟩

end QLDPCEncoding.FreeSeed.Arithmetic
