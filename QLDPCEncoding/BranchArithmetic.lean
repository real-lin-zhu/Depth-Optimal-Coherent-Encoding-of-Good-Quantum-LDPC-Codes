import QLDPCEncoding.ShiftCharge

namespace QLDPCEncoding.FastLine.NumericRows

/-- Arithmetic for all renamings performed by emitCorrect, in execution order. -/
def correctionShifts (w n : ℕ) (a l p h : NumericRows) :=
  let i := identity n
  let r := compose n l a
  let u := plus n i r
  let v := compose n u p
  let t := compose n v a
  let e := plus n u t
  let y := plus n l v
  let z := compose n e h
  composeWork w n l a + (plusWork w n i r + (composeWork w n u p +
    (composeWork w n v a + (plusWork w n u t + (plusWork w n l v +
    (composeWork w n e h + plusWork w n y z))))))

variable {w n q : ℕ} {a l p h b : NumericRows}

theorem correctionShifts_le (ha : WellFormed n a) (hl : WellFormed n l)
    (hp : WellFormed n p) (hh : WellFormed n h) (hs : extent n (correct n a l p h) ≤ 2^w) :
    correctionShifts w n a l p h ≤ (emitCorrect n a l p h).work * recordPrice w := by
  have hr := hl.compose ha
  have hu := (WellFormed.identity n).plus hr
  have hv := hu.compose hp
  have ht := hv.compose ha
  have he := hu.plus ht
  have hz := he.compose hh
  simp only [correctionShifts,emitCorrect,Counted.bind_work,emit,add_mul]
  apply le_trans _ (Nat.le_add_left _ _)
  refine Nat.add_le_add (composeWork_le hl ha ?_) (Nat.add_le_add (plusWork_le hr ?_)
    (Nat.add_le_add (composeWork_le hu hp ?_) (Nat.add_le_add (composeWork_le hv ha ?_)
    (Nat.add_le_add (plusWork_le ht ?_) (Nat.add_le_add (plusWork_le hv ?_)
    (Nat.add_le_add (composeWork_le he hh ?_) (plusWork_le hz hs)))))))
  all_goals
    simp only [correct,extent,identity,plus,compose] at hs ⊢
    omega

def seedShifts (w n : ℕ) (a l h : NumericRows) (j k : ℕ) :=
  dyadicWork w n (j+k) a + correctionShifts w n a l (dyadic n a (j+k)) h

theorem seedShifts_le (j k : ℕ) (ha : WellFormed n a) (hl : WellFormed n l)
    (hh : WellFormed n h) (hs : extent n (seed n a l h j k) ≤ 2^w) :
    seedShifts w n a l h j k ≤ (emitSeed n a l h j k).work * recordPrice w := by
  simp only [emitSeed,Counted.bind_work,add_mul]
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.add_le_add (dyadicWork_le _ ha ((correct_extent _ _ _ _ _).2.2.1.trans hs))
    (correctionShifts_le ha hl (ha.dyadic _) hh hs)

def recursiveShifts (w n q : ℕ) (a l h b : NumericRows) (k : ℕ) :=
  let x := lift n q b
  let r := compose (n*q) x a
  let d := dyadic (n*q) r k
  let p := compose (n*q) d x
  (liftWords (w+1) n q b).work + (composeWork w (n*q) x a +
    (dyadicWork w (n*q) k r + (composeWork w (n*q) d x +
      correctionShifts w (n*q) a l p h)))

theorem recursiveShifts_le (k : ℕ) (ha : WellFormed (n*q) a) (hl : WellFormed (n*q) l)
    (hh : WellFormed (n*q) h) (hb : WellFormed n b) (hn : 0 < n) (hq : 0 < q)
    (hs : extent (n*q) (recurse (n*q) a l h (lift n q b) k) ≤ 2^w) :
    recursiveShifts w n q a l h b k ≤
      (emitRecurse (n*q) a l h (lift n q b) k).work * recordPrice w := by
  have hx := hb.lift q
  have hr := hx.compose ha
  have hd := hr.dyadic k
  have hp := hd.compose hx
  have h₁ := (recurse_extent _ _ _ _ _ _ _ hq).trans hs
  have h₂ : q ≤ 2^w := by
    have hq' := Nat.le_mul_of_pos_left q hn
    unfold extent at hs
    omega
  have h₃ := (recordPrice_covers w n q (.down n) b
    ((Nat.le_add_right _ _).trans h₁) h₂ (InRange.mono hb h₁)).2.2.2
  simp only [emitRecurse,Counted.bind_work,add_mul]
  apply le_trans _ (Nat.le_add_left _ _)
  refine Nat.add_le_add h₃ (Nat.add_le_add (composeWork_le hx ha ?_)
    (Nat.add_le_add (dyadicWork_le k hr ?_) (Nat.add_le_add (composeWork_le hd hx ?_)
      (correctionShifts_le ha hl hp hh hs))))
  all_goals
    simp only [recurse,correct,extent,identity,plus,compose,dyadic] at hs ⊢
    omega

end QLDPCEncoding.FastLine.NumericRows
