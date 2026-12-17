import QLDPCEncoding.TaskGroups

namespace QLDPCEncoding.AdditiveFFT.TaskTape

abbrev Record := Tape × Tape × Bool

def decode (x : Record) : TaskCode := ⟨x.1.length,x.2.1.length,x.2.2⟩

/-- The comparison walks the two lists. Both emitted lists are charged
for copying the full record, even when all tasks have the same fields. -/
def lanes (m u k i v : Tape) : Counted (List Record) :=
  let r := strip i k
  let threshold := cross (cross m m) m
  let stop := !(fits threshold v)
  let t := groups u v r
  let extra := if stop then [] else t.value
  let d := if stop then u else strip [()] u
  let ls : List Record := extra.map (fun _ => (u,r,false)) ++ v.map (fun _ => (d,r,stop))
  ⟨ls,t.work + 16*(1+m.length+u.length+k.length+i.length+v.length+threshold.length) +
    ls.length*(8*(u.length+k.length+3))⟩

theorem lanes_spec (m u k i v : Tape) :
    (lanes m u k i v).value.map decode =
      degreeCodes m.length u.length k.length i.length v.length := by
  have h : (cross (cross m m) m).length = m.length^3 := by
    simp [pow_succ]
  have he : fits (cross (cross m m) m) v = decide (m.length^3 ≤ v.length) := by
    rw [Bool.eq_iff_iff,fits_spec,h,decide_eq_true_eq]
  by_cases hz : v.length < m.length^3
  · simp [lanes,he,hz,not_le.mpr hz,degreeCodes,extraRows,List.map_const',decode]
  · simp [lanes,he,hz,le_of_not_gt hz,degreeCodes,extraRows,List.map_const',decode,(groups_spec u v (strip i k)).1]

theorem lanes_work (m u k i v : Tape) (hm : 4 ≤ m.length) (hu : u.length ≤ m.length)
    (hk : k.length ≤ m.length) (hi : i.length ≤ m.length)
    (hv : v.length+1 ≤ m.length^22) : (lanes m u k i v).work ≤ m.length^33 := by
  let n := m.length
  obtain ⟨ha,hb⟩ := group_bounds u v (strip i k) hm hu hv (by rw [strip_length]; omega)
  have he : (cross (cross m m) m).length = m.length^3 := by simp [pow_succ]
  have hh : (lanes m u k i v).value.length ≤ m.length^24+m.length^22 := by
    simp only [lanes,List.length_append,List.length_map]
    split
    · rw [List.length_nil]; omega
    · omega
  change (groups u v (strip i k)).work +
    16*(1+m.length+u.length+k.length+i.length+v.length+(cross (cross m m) m).length) +
    (lanes m u k i v).value.length*(8*(u.length+k.length+3)) ≤ _
  rw [he]
  have hl : v.length ≤ m.length^22 := by omega
  calc
    _ ≤ n^29+16*(1+n+n+n+n+n^22+n^3)+(n^24+n^22)*(8*(n+n+3)) := by
      unfold n
      gcongr
    _ ≤ 256*n^29 := by
      have h (j : ℕ) (hj : j ≤ 29) := Nat.pow_le_pow_right (n := n) (by unfold n; omega) hj
      linarith only [h 0 (by decide),h 1 (by decide),h 3 (by decide),h 22 (by decide),
        h 24 (by decide),h 23 (by decide),h 25 (by decide)]
    _ ≤ n^33 := by
      rw [show 33 = 4+29 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 256 ≤ 4^4).trans (Nat.pow_le_pow_left hm _))

end QLDPCEncoding.AdditiveFFT.TaskTape
