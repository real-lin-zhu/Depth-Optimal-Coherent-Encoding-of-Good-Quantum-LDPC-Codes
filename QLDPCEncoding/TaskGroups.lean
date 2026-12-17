import QLDPCEncoding.TaskTapes

namespace QLDPCEncoding.AdditiveFFT.TaskTape

def groups (u v r : Tape) : Counted Tape :=
  let t := grow u u [] [()]
  let s := t.value.1
  let cap := t.value.2
  let period := cross u s
  let rest := strip [()] v
  let b := blocks period rest rest
  let chunk := cross ((r.zip cap).map Prod.fst) s
  let out := cross (()::b.value) chunk
  ⟨out,t.work+b.work+
    16*(1+u.length+v.length+r.length+period.length+cap.length+chunk.length+out.length)⟩

theorem groups_spec (u v r : Tape) :
    let z := groups u v r
    let s := Nat.clog 2 u.length
    let a := min r.length (2^s)*s
    z.value.length = sharedSize u.length v.length r.length ∧
    z.work ≤ 1+u.length*(16*(u.length+1)) +
      (1+(v.length-1)*(8*(u.length*s+1))) +
      16*(1+u.length+v.length+r.length+u.length*s+2^s+a+symbols u.length v.length s*a) := by
  have hs : Nat.clog 2 u.length ≤ u.length := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨he,hc,hw⟩ := grow_spec u u [] [()] rfl (Nat.zero_le _) (by simpa using hs)
  have hb := blocks_spec (cross u (grow u u [] [()]).value.1)
    (strip [()] v) (strip [()] v) le_rfl
  simp only [cross_length,he,strip_length,List.length_cons,List.length_nil] at hb
  simp only [groups,cross_length,he,hc,List.length_map,List.length_zip,List.length_cons,
    hb.1,sharedSize,symbols]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add hw hb.2) _⟩

variable {m : ℕ}

theorem group_bounds (u v r : Tape) (hm : 4 ≤ m) (hu : u.length ≤ m)
    (hv : v.length+1 ≤ m^22) (hr : r.length ≤ m) :
    (groups u v r).value.length ≤ m^24 ∧ (groups u v r).work ≤ m^29 := by
  let s := Nat.clog 2 u.length
  have hs : s ≤ m := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hu
  have hc : 2^s ≤ 2*m := by
    by_cases h : 1 < u.length
    · exact (fieldSize _ h).2.2.trans (by omega)
    have hz : s = 0 := Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by rw [pow_zero]; omega))
    rw [hz,pow_zero]; omega
  have hn : symbols u.length v.length s ≤ m^22 := by
    unfold symbols
    have hh := Nat.div_le_self (v.length-1) (u.length*s)
    omega
  have ha : min r.length (2^s)*s ≤ m^2 := by
    rw [sq]; exact Nat.mul_le_mul ((min_le_left _ _).trans hr) hs
  have ho := (Nat.mul_le_mul hn ha).trans_eq (pow_add m 22 2).symm
  have hq : u.length*s ≤ m^2 := (Nat.mul_le_mul hu hs).trans_eq (sq _).symm
  obtain ⟨he,hw⟩ := groups_spec u v r
  refine ⟨he.le.trans ho,hw.trans ?_⟩
  change 1+u.length*(16*(u.length+1)) + (1+(v.length-1)*(8*(u.length*s+1))) +
    16*(1+u.length+v.length+r.length+u.length*s+2^s+min r.length (2^s)*s+
      symbols u.length v.length s*(min r.length (2^s)*s)) ≤ _
  calc
    _ ≤ 1+m*(16*(m+1)) + (1+m^22*(8*(m^2+1))) +
        16*(1+m+m^22+m+m^2+2*m+m^2+m^24) := by
      have hl : v.length ≤ m^22 := by omega
      have ht : v.length-1 ≤ m^22 := by omega
      gcongr
    _ ≤ 256*m^24 := by
      have h (i : ℕ) (hi : i ≤ 24) := Nat.pow_le_pow_right (n := m) (by omega) hi
      linarith only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 22 (by decide)]
    _ ≤ _ := by
      rw [show 29 = 5+24 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 256 ≤ 4^5).trans (Nat.pow_le_pow_left hm _))

end QLDPCEncoding.AdditiveFFT.TaskTape
