import QLDPCEncoding.NumericVolume

namespace QLDPCEncoding.FastLine.NumericRows

/-- One pass visits the row descriptor, layer headers and emitted pairs.
The unit here is a record, before pricing the arithmetic on its fields. -/
def emit (a : NumericRows) (passes : ℕ := 1) : Counted NumericRows :=
  ⟨a,passes*a.volume⟩

def emitCorrect (n : ℕ) (a l p h : NumericRows) : Counted NumericRows := do
  let i ← emit (identity n)
  let r ← emit (compose n l a)
  let w ← emit (plus n i r)
  let v ← emit (compose n w p)
  let t ← emit (compose n v a)
  let e ← emit (plus n w t)
  let y ← emit (plus n l v)
  let z ← emit (compose n e h)
  emit (plus n y z)

theorem emitCorrect_spec (n : ℕ) (a l p h : NumericRows) :
    let t := emitCorrect n a l p h
    t.value = correct n a l p h ∧
    t.work ≤ 9*t.value.volume ∧ a.volume ≤ t.value.volume ∧ p.volume ≤ t.value.volume := by
  simp only [emitCorrect,Counted.bind_value,Counted.bind_work,emit,correct,one_mul,
    volume_plus,volume_compose]
  have ha : 1 ≤ a.volume := Nat.le_add_right _ _
  have hl : 1 ≤ l.volume := Nat.le_add_right _ _
  have hp : 1 ≤ p.volume := Nat.le_add_right _ _
  have hh : 1 ≤ h.volume := Nat.le_add_right _ _
  have hi : 1 ≤ (identity n).volume := Nat.le_add_right _ _
  exact ⟨trivial,by omega⟩

def emitSeed (n : ℕ) (a l h : NumericRows) (j k : ℕ) : Counted NumericRows := do
  let s ← emit a
  let p ← emit (dyadic n s (j+k)) 5
  emitCorrect n s l p h

def emitRecurse (n : ℕ) (a l h b : NumericRows) (k : ℕ) : Counted NumericRows := do
  let s ← emit a
  let x ← emit b
  let r ← emit (compose n x s)
  let d ← emit (dyadic n r k) 5
  let p ← emit (compose n d x)
  emitCorrect n s l p h

theorem emitSeed_spec (n : ℕ) (a l h : NumericRows) (j k : ℕ) :
    let t := emitSeed n a l h j k
    t.value = seed n a l h j k ∧ t.work ≤ 15*t.value.volume := by
  simp only [emitSeed,emit,Counted.bind_value,Counted.bind_work,seed]
  obtain ⟨he,hw,ha,hp⟩ := emitCorrect_spec n a l (dyadic n a (j+k)) h
  exact ⟨he,by omega⟩

theorem emitRecurse_spec (n : ℕ) (a l h b : NumericRows) (k : ℕ) :
    let t := emitRecurse n a l h b k
    t.value = recurse n a l h b k ∧ t.work ≤ 18*t.value.volume := by
  let r := compose n b a
  let d := dyadic n r k
  let p := compose n d b
  have hr : r.volume ≤ d.volume := by
    rw [show d = dyadic n r k from rfl,volume_dyadic]
    have h₁ := Nat.le_mul_of_pos_left (cells r.layers) (Nat.one_le_two_pow (n := k))
    change 1+cells r.layers ≤ _
    omega
  have hd : d.volume ≤ p.volume ∧ b.volume ≤ p.volume := by
    unfold p
    rw [volume_compose]
    have hb : 1 ≤ b.volume := Nat.le_add_right _ _
    have ht : 1 ≤ d.volume := Nat.le_add_right _ _
    omega
  obtain ⟨he,hw,ha,hp⟩ := emitCorrect_spec n a l p h
  simp only [emitRecurse,emit,Counted.bind_value,Counted.bind_work,recurse]
  unfold p d r at hd hr hp ha hw
  exact ⟨he,by omega⟩

end QLDPCEncoding.FastLine.NumericRows
