import QLDPCEncoding.SeedSearchCost

namespace QLDPCEncoding.FreeSeed.Arithmetic
open ExpandingTowerLevel

/-- A linear scan suffices here because the whole seed is at most as
large as the last quotient. Return the list offset in unary. -/
def locate (x : Record) : List Record → Counted ℕ
  | [] => ⟨0,1⟩
  | y :: ys =>
    let b := compareBits x y
    if b.value then ⟨0,b.work+1⟩ else
      let p := locate x ys
      ⟨p.value+1,p.work+b.work+1⟩

theorem locate_value (x : Record) (xs : List Record) (h : x ∈ xs) :
    xs[(locate x xs).value]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [locate,(compareBits_spec _ _).1]
    split
    · rename_i he; rw [he]; rfl
    · rename_i hn
      exact ih ((List.mem_cons.mp h).resolve_left hn)

theorem locate_work (x : Record) (xs : List Record) :
    (locate x xs).work ≤ xs.length*(x.length+2)+1 := by
  induction xs with
  | nil => simp [locate]
  | cons y ys ih =>
    have := (compareBits_spec x y).2
    simp only [locate,List.length_cons,Nat.succ_mul]
    split <;> dsimp only <;> omega

def cell (s : ℕ) (xs : List Record) (x y : Record) : Counted ℕ := do
  let z ← packedScan s x y
  locate z xs

def table (s : ℕ) (xs : List Record) : Counted (List (List ℕ)) :=
  Counted.scan xs fun x => Counted.scan xs (cell s xs x)

def TableSpec (s : ℕ) (xs : List Record) (rows : List (List ℕ)) : Prop :=
  rows.length = xs.length ∧ (∀ row ∈ rows, row.length = xs.length) ∧
  ∀ (i j : ℕ) (g h : seed s), xs[i]? = some (code g) → xs[j]? = some (code h) →
    ∃ row k, rows[i]? = some row ∧ row[j]? = some k ∧ xs[k]? = some (code (g*h))

theorem table_value (s : ℕ) (xs : List Record) (hall : ∀ g : seed s, code g ∈ xs) :
    TableSpec s xs (table s xs).value := by
  unfold TableSpec
  simp only [table,Counted.scan_value,List.length_map]
  refine ⟨trivial,?_,?_⟩
  · intro row hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  · intro i j g h hi hj
    rw [List.getElem?_map,hi,Option.map_some]
    refine ⟨_,(cell s xs (code g) (code h)).value,rfl,?_,?_⟩
    · rw [List.getElem?_map,hj,Option.map_some]
    · simp only [cell,Counted.bind_value,packedScan_value,code_product]
      exact locate_value _ _ (hall _)

def tableBudget (n : ℕ) :=
  let h := Nat.log 2 n + 2
  n*(n*(scanBudget h + (n*(9*h+2)+1)))

theorem table_work (s : ℕ) (hs : 1 ≤ s) (xs : List Record)
    (hn : xs.length = Fintype.card (seed s)) :
    (table s xs).work ≤ tableBudget xs.length := by
  let h := Nat.log 2 xs.length + 2
  have hw : (words s).length ≤ h := by
    unfold h
    rw [hn]
    have := length_words s
    have := size s hs
    omega
  have hl (x y : Record) : (packedScan s x y).value.length ≤ 9*h := by
    rw [packedScan,Counted.scan_value,List.length_map]
    have he := length_pack s (unpack s x)
    rw [pack,List.length_map] at he
    rw [he]; gcongr
  have hc (x y : Record) :
      (cell s xs x y).work ≤ scanBudget h + (xs.length*(9*h+2)+1) := by
    rw [cell,Counted.bind_work]
    apply Nat.add_le_add
    · unfold h; rw [hn]; exact packedScan_work s hs _ _
    · apply (locate_work _ _).trans
      gcongr
      exact hl x y
  exact Counted.scan_work_le _ _ _ fun x _ => Counted.scan_work_le _ _ _ fun y _ => hc x y

def buildTable (s : ℕ) (generators : List Record) (identity : Record) :
    Option (Counted (List Record × List (List ℕ))) := do
  let z ← run s generators [identity] 0
  let rows := table s z.value
  return ⟨(z.value,rows.value),z.work+rows.work⟩

theorem seedTable {I : Type} {r : ℕ} (u : I → Γ) (order : Fin r ≃ I)
    (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ) (t : ℕ) :
    let m := t+2
    let n := Fintype.card (seed m)
    let v := (List.finRange r).map (fun i => pack m (coefficients (u (order i)).val.val))
    ∃ z, buildTable m v (pack m (coefficients 1)) = some z ∧
      z.value.1.Nodup ∧ (∀ x, x ∈ z.value.1 ↔ ∃ g : seed m, code g = x) ∧
      z.value.1.length = n ∧ TableSpec m z.value.1 z.value.2 ∧
      z.work ≤ n * stepBudget n r + tableBudget n := by
  intro m n v
  obtain ⟨z,hz,hn,ha,hl,hw⟩ := seedScan u order inv hi hk hd t
  have ht := table_work m (by unfold m; omega) z.value hl
  rw [hl] at ht
  change run m v [pack m (coefficients 1)] 0 = some z at hz
  simp only [buildTable,hz,Option.pure_def]
  exact ⟨_,rfl,hn,ha,hl,table_value _ _ (fun g => (ha _).mpr ⟨g,rfl⟩),Nat.add_le_add hw ht⟩

end QLDPCEncoding.FreeSeed.Arithmetic
