import QLDPCEncoding.TailBatches
import QLDPCEncoding.Counted

namespace QLDPCEncoding.TailEvaluation
variable {α : Type} (w : α → ℕ) (cap : ℕ)

/-- Retain the size of the first batch so each comparison takes one
addition. The charge counts an input read, addition, comparison,
header update and two list writes. -/
def scanPacks : List α → Counted (ℕ × List (List α))
  | [] => ⟨(0,[]),1⟩
  | x::xs =>
    let z := scanPacks xs
    let r := w x
    let p := match z.value.2 with
      | [] => (r,[[x]])
      | b::bs =>
        let i := r+z.value.1
        if i ≤ cap then (i,(x::b)::bs) else (r,[x]::b::bs)
    ⟨p,z.work+6⟩

theorem scanPacks_work (xs : List α) :
    (scanPacks w cap xs).work = 1+xs.length*6 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanPacks,ih,List.length_cons,Nat.succ_mul,add_assoc]

private theorem mass_nat (xs : List α) :
    mass (fun i => (w i : ℝ)) xs = ((xs.map w).sum : ℝ) := by
  induction xs <;> simp_all

theorem scanPacks_spec (xs : List α) (c : ℝ)
    (hc : ∀ i : ℕ, i ≤ cap ↔ (i : ℝ) ≤ c) :
    let z := (scanPacks w cap xs).value
    z.2 = pack (fun i => (w i : ℝ)) c xs ∧
    z.1 = ((z.2.headD []).map w).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨he,hm⟩ := ih
    rw [scanPacks,pack,← he]
    dsimp only
    rw [hm]
    cases h : (scanPacks w cap xs).value.2 with
    | nil => simp
    | cons b bs =>
      have ht : w x+(b.map w).sum ≤ cap ↔
          (w x : ℝ) + mass (fun i => (w i : ℝ)) b ≤ c := by
        rw [hc,mass_nat,Nat.cast_add]
      by_cases h' : w x+(b.map w).sum ≤ cap
      · simp [h',ht.mp h']
      · simp [h',mt ht.mpr h']

def batchCap (m k q : ℕ) := (m-2*k)*q/(32*m)

theorem batchCap_spec {m k q : ℕ} (hm : 0 < m) (hk : 2*k ≤ m) (i : ℕ) :
    i ≤ batchCap m k q ↔ (i : ℝ) ≤ ((m:ℝ)/2-k)/(16*m)*q := by
  rw [batchCap,Nat.le_div_iff_mul_le (by positivity)]
  have h : (i*(32*m) : ℕ) ≤ (m-2*k)*q ↔
      (i : ℝ)*(32*m) ≤ ((m:ℝ)-2*k)*q := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk]
    push_cast
    rfl
  rw [h,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  constructor <;> intro hi <;> linarith

end QLDPCEncoding.TailEvaluation
