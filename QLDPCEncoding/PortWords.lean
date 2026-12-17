import QLDPCEncoding.PairBits

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation

/-- Pair already computed words without decoding and re-encoding the inputs. -/
def pairWords (w : ℕ) (a b : List Bool) : Counted (List Bool) :=
  let h := subtractBits a b false
  let z := if h.value.1 then
    let r := BinaryAddress.combine w b b a
    (⟨r.value,r.work+3*w⟩ : Counted _)
  else
    let t := BinaryAddress.combine w a a a
    let u := plus t.value b false
    ⟨u.value,t.work+3*w+u.work+w⟩
  ⟨z.value,h.work+z.work+2*w⟩

theorem pairWords_eq (w a b : ℕ) :
    pairWords w (digits w a) (digits w b) = pairBits w a b := rfl

theorem padWord {d w n : ℕ} (hd : d ≤ w) (hn : n < 2^d) :
    digits d n ++ List.replicate (w-d) false = digits w n := by
  induction d generalizing w n with
  | zero =>
    rw [pow_zero] at hn
    obtain rfl : n = 0 := by omega
    simp only [digits,List.nil_append,Nat.sub_zero]
    clear hd hn
    induction w with
    | zero => rfl
    | succ w ih => simp [digits,List.replicate_succ,ih]
  | succ d ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at hn
      simp only [digits,List.cons_append,Nat.succ_sub_succ_eq_sub]
      rw [ih (by omega) (by omega)]

def boundaryWord (d w : ℕ) (x : List Bool) : Counted (List Bool) :=
  let r := pairWords w (digits w 0) (x ++ List.replicate (w-d) false)
  ⟨r.value,r.work+2*w⟩

def scratchWord (d w : ℕ) (x y : List Bool) : Counted (List Bool) :=
  let s := increment (x.take d)
  let r := pairWords w (s.value ++ List.replicate (w-d) false) y
  ⟨r.value,r.work+s.work+d+w⟩

theorem boundaryWord_spec {d w n : ℕ} (hd : d ≤ w) (hn : n < 2^d) :
    let z := boundaryWord d w (digits d n)
    z.value = digits w (Nat.pair 0 n) ∧ z.work ≤ 30*(1+w)^2 := by
  obtain ⟨he,hc⟩ := pairBits_spec w 0 n (by positivity)
    (hn.trans_le (Nat.pow_le_pow_right (by decide) hd))
  simp only [boundaryWord,padWord hd hn,pairWords_eq,he]
  exact ⟨trivial,by nlinarith⟩

theorem scratchWord_spec {d w u i j : ℕ} (hd : d ≤ w) (hu : d ≤ u)
    (hi : i+1 < 2^d) (hj : j < 2^w) :
    let z := scratchWord d w (digits u i) (digits w j)
    z.value = digits w (Nat.pair (i+1) j) ∧ z.work ≤ 30*(1+w)^2 := by
  obtain ⟨he,hc⟩ := pairBits_spec w (i+1) j
    (hi.trans_le (Nat.pow_le_pow_right (by decide) hd)) hj
  obtain ⟨ha,hb⟩ := increment_spec d i
  simp only [scratchWord,takeDigits hu,ha,padWord hd hi,pairWords_eq,he]
  exact ⟨trivial,by nlinarith⟩

end QLDPCEncoding.BinaryAddress
