import QLDPCEncoding.NumberedTransform

namespace QLDPCEncoding.TailEvaluation

/-- Low bit first. The counter wraps after the all-ones vector. -/
def increment : List Bool → Counted (List Bool)
  | [] => ⟨[],1⟩
  | false :: bs => ⟨true :: bs,2⟩
  | true :: bs =>
    let next := increment bs
    ⟨false :: next.value,2+next.work⟩

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d+1, x => decide (x%2 = 1) :: digits d (x/2)

theorem increment_spec (d x : ℕ) :
    (increment (digits d x)).value = digits d (x+1) ∧
    (increment (digits d x)).work ≤ 2*d+1 := by
  induction d generalizing x with
  | zero => simp [digits,increment]
  | succ d ih =>
    obtain ⟨he,hw⟩ := ih (x/2)
    by_cases hx : x%2 = 1
    · have hn : (x+1)%2 ≠ 1 := by omega
      have hq : (x+1)/2 = x/2+1 := by omega
      simp only [digits,hx,decide_true,hn,decide_false,hq,increment,he]
      exact ⟨trivial,by omega⟩
    · have h : (x+1)%2 = 1 := by omega
      have hq : (x+1)/2 = x/2 := by omega
      simp [digits,hx,h,hq,increment]
      omega

def enumerateBits : ℕ → List Bool → Counted (List (List Bool))
  | 0, _ => ⟨[],1⟩
  | k+1, bs =>
    let next := increment bs
    let tail := enumerateBits k next.value
    ⟨bs :: tail.value, next.work + 2 + tail.work⟩

theorem enumerateBits_spec (d k x : ℕ) :
    let t := enumerateBits k (digits d x)
    t.value = (List.range k).map (fun j => digits d (x+j)) ∧
    t.work ≤ 1 + k*(2*d+3) := by
  induction k generalizing x with
  | zero => simp [enumerateBits]
  | succ k ih =>
    obtain ⟨he,hw⟩ := increment_spec d x
    obtain ⟨hv,hb⟩ := ih (x+1)
    simp only [enumerateBits,he,hv,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,Nat.add_zero]
    rw [Nat.succ_mul k]
    constructor
    · simp [add_assoc,add_comm 1]
    · omega

def bitMasks (d : ℕ) :=
  enumerateBits (2^d) (List.replicate d false)

theorem bitMasks_spec (d : ℕ) :
    (bitMasks d).value = (List.range (2^d)).map (digits d) ∧
    (bitMasks d).work ≤ 1 + 2^d*(2*d+3) := by
  have hz : digits d 0 = List.replicate d false := by
    induction d with
    | zero => rfl
    | succ d ih => simp [digits,ih,List.replicate_succ]
  simpa [bitMasks,hz] using enumerateBits_spec d (2^d) 0

def asMask (d : ℕ) (bs : List Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i => bs[i.val]? = some true

theorem digit_at {j d : ℕ} (h : j < d) (x : ℕ) :
    (digits d x)[j]? = some (decide (x / 2^j % 2 = 1)) := by
  induction d generalizing j x with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => simp [digits]
    | succ j =>
      rw [digits,List.getElem?_cons_succ,ih (by omega),Nat.div_div_eq_div_mul,pow_succ']

theorem bitMasks_eq (d : ℕ) :
    (bitMasks d).value.map (asMask d) = masks d := by
  rw [(bitMasks_spec d).1,List.map_map,masks]
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_finRange]
  ext j
  simp only [Function.comp_apply,asMask,Finset.mem_filter,Finset.mem_univ,true_and,
    digit_at j.isLt,Option.some.injEq,decide_eq_true_eq]
  have hi0 : i < 2^d := by simpa using hi
  change _ ↔ j ∈ Finset.univ.filter (fun k : Fin d =>
    finFunctionFinEquiv.symm (⟨i,hi0⟩ : Fin (2^d)) k = (1 : Fin 2))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
  rfl

end QLDPCEncoding.TailEvaluation
