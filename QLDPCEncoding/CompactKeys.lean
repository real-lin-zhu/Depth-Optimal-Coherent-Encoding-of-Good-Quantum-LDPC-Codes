import QLDPCEncoding.RecordOrder

namespace QLDPCEncoding.BitListing

/-- Keep the last record of each contiguous run of equal keys. -/
def compact : List ℕ → List ℕ
  | [] => []
  | [k] => [k]
  | k::j::ks => if k = j then compact (j::ks) else k :: compact (j::ks)

theorem compact_mem (i : ℕ) (ks : List ℕ) : i ∈ compact ks ↔ i ∈ ks := by
  induction ks with
  | nil => simp [compact]
  | cons k ks ih =>
    cases ks with
    | nil => rfl
    | cons j js =>
      rw [compact]
      split
      · subst k; simp [ih]
      · simp only [List.mem_cons,ih]

theorem compact_nodup {ks : List ℕ} (h : ks.Pairwise (· ≤ ·)) :
    (compact ks).Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    obtain ⟨le,hs⟩ := List.pairwise_cons.mp h
    cases ks with
    | nil => exact List.nodup_singleton _
    | cons j js =>
      rw [compact]
      split
      · exact ih hs
      · refine List.nodup_cons.mpr ⟨?_,ih hs⟩
        rw [compact_mem,List.mem_cons]
        have hkj := le j (by simp)
        rintro (e|e)
        · contradiction
        · have := (List.pairwise_cons.mp hs).1 k e
          omega

def numberKeys (w : ℕ) (ks : List ℕ) : Counted (List ℕ) := do
  let sorted ← sortRecords (fun a b => decide (a ≤ b)) w ks
  (⟨compact sorted,1+ks.length*(6*w+6)⟩ : Counted _)

theorem numberKeys_spec (w : ℕ) (ks : List ℕ) :
    let z := numberKeys w ks
    z.value.Nodup ∧ (∀ k, k ∈ z.value ↔ k ∈ ks) ∧
    z.work ≤ 1+ks.length*((5*Nat.clog 2 ks.length+7)*(w+1)) := by
  obtain ⟨p,h,b⟩ := sortRecords_spec (fun a b => decide (a ≤ b)) w ks
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp [le_total])
  simp only [decide_eq_true_eq] at h
  refine ⟨compact_nodup h,fun k => (compact_mem k _).trans p.mem_iff,?_⟩
  simp only [numberKeys,Counted.bind_work]
  exact (Nat.add_le_add_right b _).trans_eq (by ring)

end QLDPCEncoding.BitListing
