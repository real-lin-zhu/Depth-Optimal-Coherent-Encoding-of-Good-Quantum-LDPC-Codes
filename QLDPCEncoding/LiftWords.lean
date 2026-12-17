import QLDPCEncoding.BitRows

namespace QLDPCEncoding.FastLine.NumericRows
open TailEvaluation

def liftWordLayer (w n q s : ℕ) (l : List (ℕ × ℕ)) : Counted (List WordPair) :=
  if l.isEmpty then ⟨[],1⟩ else
    let t := Counted.scan (List.range q) fun k => Counted.scan l (wirePair w (liftBits w n q s k))
    ⟨t.value.flatten,1+t.work+q*(2*w+4)+q*l.length⟩

theorem liftWordLayer_spec (w n q s : ℕ) (l : List (ℕ × ℕ)) (hn : 2*n < 2^w)
    (hq : q ≤ 2^w) (h : ∀ p ∈ l, p.1 < 2^w ∧ p.2 < 2^w) :
    let t := liftWordLayer w n q s l
    t.value = (liftLayer n q s l).map (Prod.map (digits w) (digits w)) ∧
    t.work ≤ 1+q*l.length*(90*(1+w)^2) := by
  by_cases he : l.isEmpty
  · simp [liftWordLayer,liftLayer,he]
  have aux (k : ℕ) (hk : k ∈ List.range q) :
      Realizes w (40*(1+w)^2) (liftIndex n q s k) (liftBits w n q s k) :=
    fun i hi => liftBits_spec w n q s k i hn hi (lt_of_lt_of_le (List.mem_range.mp hk) hq)
  have hc := Counted.scan_work_le (List.range q)
    (fun k => Counted.scan l (wirePair w (liftBits w n q s k))) (l.length*(2*(40*(1+w)^2)))
    (fun k hk => ((aux k hk).pairs l h).2)
  rw [List.length_range] at hc
  simp only [liftWordLayer,liftLayer,if_neg he]
  constructor
  · rw [Counted.scan_value,List.map_flatMap]
    rw [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun k hk => ((aux k hk).pairs l h).1
  · have hq' : q ≤ q*l.length := Nat.le_mul_of_pos_right _ (by
      cases l <;> simp_all)
    have hp := Nat.mul_le_mul_right (2*w+4) hq'
    nlinarith only [hc,hp,Nat.zero_le (q*l.length),Nat.zero_le (q*l.length*w),
      Nat.zero_le (q*l.length*w^2)]

def liftWords (w n q : ℕ) (x : NumericRows) :=
  Counted.scan x.layers (liftWordLayer w n q x.span)

theorem liftWords_spec (w n q : ℕ) (x : NumericRows) (hn : 2*n < 2^w)
    (hq : q ≤ 2^w) (h : Bounded (2^w) x) :
    let t := liftWords w n q x
    t.value = words w (lift n q x).layers ∧ t.work ≤ (lift n q x).volume*(90*(1+w)^2) := by
  have hs (l : List (ℕ × ℕ)) (hl : l ∈ x.layers) :=
    liftWordLayer_spec w n q x.span l hn hq
      (fun p hp => h p (List.mem_flatten.mpr ⟨l,hl,hp⟩))
  constructor
  · simp only [liftWords,Counted.scan_value,lift,words,List.map_map]
    exact List.map_congr_left fun l hl => (hs l hl).1
  · rw [volume_lift]
    apply (Counted.scan_work_le_sum x.layers (liftWordLayer w n q x.span)
      (fun l => 1+q*l.length*(90*(1+w)^2)) (fun l hl => (hs l hl).2)).trans
    have aux (ls : Lines) :
        (ls.map fun l => 1+q*l.length*(90*(1+w)^2)).sum =
          ls.length+q*ls.flatten.length*(90*(1+w)^2) := by
      induction ls with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.length_cons,List.flatten_cons,List.length_append]
        ring
    rw [aux]
    ring_nf
    omega

end QLDPCEncoding.FastLine.NumericRows
