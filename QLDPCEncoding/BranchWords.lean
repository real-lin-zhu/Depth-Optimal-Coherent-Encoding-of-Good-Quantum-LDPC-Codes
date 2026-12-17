import QLDPCEncoding.WordReindex

namespace QLDPCEncoding.FastLine.NumericRows
open TailProjection AdditiveFFT

variable {X Y : Type} {n : ℕ} (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y)
    {w price : ℕ} {perm : List Bool → Counted (List Bool)}

def finishRows (x : Counted NumericRows) : Counted NumericRows := do
  let y ← x
  emit (reindex o p e y)

def Charged (w n price : ℕ) (perm : List Bool → Counted (List Bool))
    (before : NumericRows) (shifts : ℕ) (t : Counted NumericRows) :=
  let z := writePairs (w+1) (permutePort (w+1) n perm) before.layers
  WellFormed n t.value ∧
    z.value = words (w+1) t.value.layers ∧
    shifts+z.work ≤ (forwardCharge price t).work * recordPrice w

theorem finishRows_charged (hw : 2 ≤ w)
    (h : PortMap o p e (w+1) (price+36*(1+(w+1))^2) perm)
    (x : Counted NumericRows) (hy : WellFormed n x.value) (s : ℕ)
    (hs : s ≤ x.work * recordPrice w)
    (hx : extent n (finishRows o p e x).value ≤ 2^w) :
    Charged w n price perm x.value s (finishRows o p e x) := by
  obtain ⟨he,hb⟩ := reindex_price o p e hw h x.value hy hx
  refine ⟨hy.reindex o p e,he,(Nat.add_le_add hs hb).trans ?_⟩
  simp only [forwardCharge,finishRows,Counted.bind_work,Counted.bind_value,emit,add_mul]
  rw [← add_assoc]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (recordPrice_pos _)) _

variable {A K I G : Type} [Fintype A] {m : ℕ} (layout : A × K ≃ I × G)
    (jo : Fin (Fintype.card A) ≃ A) (e : Finset (Fin m) ≃ K)
    (out : Fin (Fintype.card A*2^m) ≃ I × G)

theorem emitFrom_charged [Nonempty A] (hw : 2 ≤ w)
    (hperm : PortMap (kernelEnum jo (Equiv.refl _) e) out layout (w+1)
      (price+36*(1+(w+1))^2) perm)
    (a l h : NumericRows) (k : ℕ)
    (ha : WellFormed (Fintype.card A*2^m) a)
    (hl : WellFormed (Fintype.card A*2^m) l)
    (hh : WellFormed (Fintype.card A*2^m) h) :
    let n := Fintype.card A*2^m
    let t := emitFrom layout jo e out a l h k
    (∀ j, extent n (t.1 j).value ≤ 2^w →
      Charged w n price perm (seed n a l h j k) (seedShifts w n a l h j k) (t.1 j)) ∧
    (∀ b, WellFormed (Fintype.card A) b → extent n (t.2 b).value ≤ 2^w →
      Charged w n price perm (recurse n a l h (lift (Fintype.card A) (2^m) b) k)
        (recursiveShifts w (Fintype.card A) (2^m) a l h b k) (t.2 b)) := by
  intro n t
  constructor
  · intro j hs
    exact finishRows_charged _ _ _ hw hperm (emitSeed n a l h j k) (ha.seed hl hh j k)
      _ (seedShifts_le j k ha hl hh hs) hs
  · intro b hb hs
    exact finishRows_charged _ _ _ hw hperm
      (emitRecurse n a l h (lift (Fintype.card A) (2^m) b) k)
      (ha.recurse hl hh (hb.lift _) k) _
      (recursiveShifts_le k ha hl hh hb Fintype.card_pos (by positivity) hs) hs

end QLDPCEncoding.FastLine.NumericRows
