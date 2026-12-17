import QLDPCEncoding.FieldSearch
import QLDPCEncoding.MaskScan

namespace QLDPCEncoding.AdditiveFFT.BinaryField
open TailEvaluation

variable {α : Type} {s : ℕ}

/-- Stop at the first successful test. Charge the test and one
branch per visited element, including the final empty list test. -/
def first (test : α → Counted Bool) : List α → Counted (Option α)
  | [] => ⟨none,1⟩
  | x :: xs =>
    let a := test x
    if a.value then ⟨some x,a.work+1⟩
    else
      let t := first test xs
      ⟨t.value,a.work+1+t.work⟩

theorem first_value (test : α → Counted Bool) (xs : List α) :
    (first test xs).value = xs.find? (fun x => (test x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [first,List.find?_cons]
    split <;> simp_all

theorem first_work (test : α → Counted Bool) (xs : List α) (b : ℕ)
    (h : ∀ x ∈ xs, (test x).work ≤ b) :
    (first test xs).work ≤ 1 + xs.length*(b+1) := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    rw [List.length_cons,Nat.succ_mul,first]
    split <;> dsimp only <;> omega

/-- Two coefficient reads and two field operations per convolution
term, followed by the leading-bit adjustment and equality test. -/
def mismatch (u a b : Word s) (k : ℕ) : Counted Bool :=
  ⟨decide ((if k = s then 1 else 0) + bit u k ≠ productBit a b k),4*(k+1)+4⟩

def sameProduct (u a b : Word s) : Counted Bool :=
  Option.isNone <$> first (mismatch u a b) (List.range (2*s+1))

theorem sameProduct_value (u a b : Word s) :
    (sameProduct u a b).value = matchesProduct u a b := by
  apply Bool.eq_iff_iff.mpr
  simp [sameProduct,first_value,List.find?_eq_none,mismatch,matchesProduct]

def checkCandidate (xs : List (Word s)) (u : Word s) : Counted Bool :=
  Option.isNone <$> first (fun a =>
    Option.isSome <$> first (sameProduct u a) xs) xs

theorem checkCandidate_value (u : Word s) :
    (checkCandidate (masks s) u).value = passes u := by
  apply Bool.eq_iff_iff.mpr
  simp [checkCandidate,first_value,List.find?_eq_none,sameProduct_value,passes]

def runSearch (s : ℕ) : Counted (Option (Word s)) := do
  let bits ← bitMasks s
  let xs ← Counted.scan bits (Suffix.maskFromBits s)
  first (checkCandidate xs) xs

theorem runSearch_eq (s : ℕ) : (runSearch s).value = search s := by
  simp only [runSearch,Counted.bind_value,Counted.scan_value,Suffix.maskFromBits,
    bitMasks_eq,first_value,checkCandidate_value,search]

def bound (s k : ℕ) :=
  let c := 1+(2*s+1)*(4*(2*s+1)+4+1)
  let pair := 1+k*((1+k*(c+1))+1)
  1+k*(2*s+3)+(k*(s*(s+1)+2*s+2)+(1+k*(pair+1)))

theorem runSearch_work (s : ℕ) : (runSearch s).work ≤ bound s (2^s) := by
  have hc (u a b : Word s) :
      (sameProduct u a b).work ≤ 1+(2*s+1)*(4*(2*s+1)+4+1) := by
    rw [sameProduct,Counted.map_work]
    apply (first_work _ _ (4*(2*s+1)+4) ?_).trans_eq (by rw [List.length_range])
    intro k hk
    have := List.mem_range.mp hk
    unfold mismatch
    dsimp only
    omega
  let c := 1+(2*s+1)*(4*(2*s+1)+4+1)
  have hl : (masks s).length = 2^s := by simp [masks]
  have ha (u : Word s) :
      (checkCandidate (masks s) u).work ≤ 1+2^s*((1+2^s*(c+1))+1) := by
    rw [checkCandidate,Counted.map_work]
    apply (first_work _ _ (1+2^s*(c+1)) ?_).trans_eq (by rw [hl])
    intro a _
    rw [Counted.map_work]
    exact (first_work _ _ c (fun b _ => hc u a b)).trans_eq (by rw [hl])
  have he : (Counted.scan (bitMasks s).value (Suffix.maskFromBits s)).value = masks s := by
    rw [Counted.scan_value]
    exact bitMasks_eq _
  rw [runSearch,Counted.bind_work,Counted.bind_work,he]
  refine Nat.add_le_add (bitMasks_spec s).2 (Nat.add_le_add ?_ ?_)
  · exact (Counted.scan_work_le _ _ (s*(s+1)+2*s+2) (fun _ _ => le_rfl)).trans_eq
      (by rw [(bitMasks_spec s).1,List.length_map,List.length_range])
  · exact (first_work _ _ _ (fun u _ => ha u)).trans_eq (by rw [hl])

/-- At the row-group field size the search charge is bounded by
an explicit polynomial of degree five in the number of variables. -/
theorem search_polynomial {u : ℕ} (hu : 2^s ≤ 2*u) :
    (runSearch s).work ≤ bound (2*u) (2*u) := by
  have hs : s ≤ 2*u := Nat.lt_two_pow_self.le.trans hu
  apply (runSearch_work s).trans
  unfold bound
  dsimp only
  gcongr

end QLDPCEncoding.AdditiveFFT.BinaryField
