import QLDPCEncoding.BackwardPort

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT InverseListing BinaryAddress TailEvaluation

private theorem scanAllowance {X Y Z : Type} (xs : List X)
    (f : X → Counted Y) (g : X → Counted Z) (price extra : ℕ)
    (h : ∀ x, (f x).work ≤ ((g x).work+extra)*price) :
    (Counted.scan xs f).work ≤ ((Counted.scan xs g).work+xs.length*extra)*price := by
  rw [Counted.scan_work,Counted.scan_work]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    apply (Nat.add_le_add (h x) ih).trans_eq
    ring

variable {I G : Type} [Group G] {n : ℕ} (ar : Arithmetic G)
    (o : Fin n ≃ (I × G)) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (w : ℕ) (f : I × G → Counted (List Bool))

def translationGate (n w : ℕ) (f : I × G → Counted (List Bool))
    (t : TranslationTerm I I G) (g : G) : Counted WordPair := do
  let h ← ar.mul t.shift g
  let x ← f (t.source,g)
  let y ← f (t.destination,h)
  let z ← BinaryAddress.plus (digits w n) y false
  pure (x,z)

def translationWords (n : ℕ) : Counted WordLines :=
  Counted.scan ts fun t => Counted.scan go.items (translationGate ar n (w+1) f t)

theorem translationWords_spec (price : ℕ)
    (hf : ∀ p, (f p).value = digits (w+1) (o.symm p).val ∧
      (f p).work ≤ price+25*(1+(w+1))^2) :
    let z := translationWords ar go ts w f n
    z.value = words (w+1) (scanTranslations ar o go ts).value.layers ∧
      z.work ≤ ((scanTranslations ar o go ts).work+ts.length*(go.items.length*(2*price)))*
        recordPrice w := by
  constructor
  · simp only [translationWords,translationGate,Counted.scan_value,Counted.bind_value,
      Counted.pure_value,(hf _).1,(BinaryAddress.plus_spec _ _ _ false).1,Bool.toNat_false,add_zero,
      scanTranslations,words,List.map_map,Function.comp_def,Prod.map_apply]
  · simp only [translationWords,scanTranslations,Counted.bind_work,Counted.pure_work,Nat.add_zero]
    apply scanAllowance
    intro t
    apply scanAllowance
    intro g
    simp only [translationGate,Counted.bind_work,Counted.pure_work,Nat.add_zero,
      (hf _).1,(BinaryAddress.plus_spec _ _ _ false).2]
    have hx := (hf (t.source,g)).2
    have hy := (hf (t.destination,(ar.mul t.shift g).value)).2
    have hp := recordPrice_pos w
    have hb : 2*(25*(1+(w+1))^2)+(8*(w+1)+1) ≤ 4*recordPrice w := by
      unfold recordPrice
      nlinarith
    have hm := Nat.le_mul_of_pos_right (ar.mul t.shift g).work hp
    have hn := Nat.le_mul_of_pos_right (2*price) hp
    rw [Nat.add_mul,Nat.add_mul]
    omega

end QLDPCEncoding.FastLine.NumericRows
