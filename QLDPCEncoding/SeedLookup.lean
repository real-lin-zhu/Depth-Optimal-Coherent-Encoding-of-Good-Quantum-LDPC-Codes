import QLDPCEncoding.SeedArithmetic

namespace QLDPCEncoding.FreeSeed.Arithmetic

local instance : DecidableEq Word := fun x y =>
  decidable_of_iff (x.toList = y.toList) FreeMonoid.toList.injective.eq_iff

/-- Compare two row and column indices (four bits), compare words of
length less than s and inspect the associated bit. Charge a delimiter
for each word. No constant-time random access to the record is needed. -/
def probe (s : ℕ) (p : Address) : List Address → List Bit → Counted Bit
  | q :: qs, a :: more =>
    if p = q then ⟨a,s+7⟩ else
      let b := probe s p qs more
      ⟨b.value,s+7+b.work⟩
  | _, _ => ⟨0,1⟩

theorem probe_spec (s : ℕ) (p : Address) (l : List Address) (x : List Bit) :
    (probe s p l x).value = fetch p l x ∧ (probe s p l x).work ≤ l.length*(s+7)+1 := by
  induction l generalizing x with
  | nil => cases x <;> simp [probe,fetch]
  | cons q qs ih =>
    cases x with
    | nil => simp [probe,fetch]
    | cons a more =>
      obtain ⟨ha,hb⟩ := ih more
      rw [probe,fetch,List.length_cons,Nat.succ_mul]
      split <;> simp only [ha,true_and] <;> omega

def readTerm (s : ℕ) (x y : List Bit) (i j k : Index) (w : Word) (p : Word × Word) :
    Counted Bit :=
  let a := probe s (i,k,p.1) (addresses s) x
  let b := probe s (k,j,p.2) (addresses s) y
  ⟨if p.1*p.2 = w then a.value*b.value else 0, a.work+b.work+(4*s+5)⟩

def readEntry (s : ℕ) (x y : List Bit) (q : Address) : Counted Bit :=
  let entries := Counted.scan (List.finRange 3) fun k =>
    let row := Counted.scan (pairs s) (readTerm s x y q.1 q.2.1 k q.2.2)
    (⟨row.value.sum,row.work+1⟩ : Counted Bit)
  ⟨entries.value.sum,entries.work⟩

def packedScan (s : ℕ) (x y : List Bit) :=
  Counted.scan (addresses s) (readEntry s x y)

theorem packedScan_value (s : ℕ) (x y : List Bit) :
    (packedScan s x y).value = packedProduct s x y := by
  simp only [packedScan,packedProduct,multiply,Counted.scan_value,readEntry,readTerm,
    entry,dot,unpack,(probe_spec _ _ _ _).1]

def scanBudget (h : ℕ) :=
  9*h*(3*(h^2*(2*(9*h*(h+7)+1)+(4*h+5))+1))

theorem packedScan_work (s : ℕ) (hs : 1 ≤ s) (x y : List Bit) :
    (packedScan s x y).work ≤ scanBudget (Nat.log 2 (Fintype.card (seed s))+2) := by
  let h := Nat.log 2 (Fintype.card (seed s))+2
  have hw : (words s).length ≤ h := by
    unfold h
    have := length_words s
    have := size s hs
    omega
  have ha : (addresses s).length ≤ 9*h := by
    have he := length_pack s (unpack s x)
    rw [pack,List.length_map] at he
    rw [he]; gcongr
  have hp : (pairs s).length ≤ h^2 := by
    rw [show (pairs s).length = _ from List.length_product (words s) (words s),pow_two]
    gcongr
  have hsh : s ≤ h := by
    have hpow : s < 2^s := Nat.lt_two_pow_self
    have := length_words s
    omega
  let b := 2*(9*h*(h+7)+1)+(4*h+5)
  have ht (i j k : Index) (w : Word) (p : Word × Word) :
      (readTerm s x y i j k w p).work ≤ b := by
    have hh (p : Address) (v : List Bit) :
        (probe s p (addresses s) v).work ≤ 9*h*(h+7)+1 := by
      apply (probe_spec _ _ _ _).2.trans
      gcongr
    have := hh (i,k,p.1) x
    have := hh (k,j,p.2) y
    dsimp only [readTerm,b]
    omega
  have he (q : Address) : (readEntry s x y q).work ≤ 3*(h^2*b+1) := by
    apply (Counted.scan_work_le _ _ (h^2*b+1) ?_).trans
    · rw [List.length_finRange]
    · intro k _
      exact Nat.add_le_add_right ((Counted.scan_work_le _ _ b (fun p _ => ht _ _ k _ p)).trans
        (Nat.mul_le_mul_right b hp)) 1
  exact (Counted.scan_work_le _ _ _ (fun q _ => he q)).trans (Nat.mul_le_mul_right _ ha)

end QLDPCEncoding.FreeSeed.Arithmetic
