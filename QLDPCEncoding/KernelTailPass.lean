import QLDPCEncoding.CutoffScan

namespace QLDPCEncoding.FastLine
open TailProjection AdditiveFFT BitListing

def lowOrder (m z : ℕ) : VisitOrder (lowSet m z) :=
  cutoff fun s : Finset (Fin m) => s.card < (m-z+1)/2

def highOrder (m z : ℕ) : VisitOrder (highSet m z) :=
  cutoff fun s : Finset (Fin m) => (m-z+1)/2+z ≤ s.card

def passWidth (m g : ℕ) := (m+1)*(m+1)+16*(m+1)+10+Nat.clog 2 (2*g+(2^m+1))

def passBudget (m g d : ℕ) :=
  (1+d+2*g+2^m)*(64*(passWidth m g+1)^2)

variable {A K : Type} [Fintype A] [DecidableEq A] [CommGroup K] [Fintype K] [DecidableEq K]
    {m : ℕ} (jo : Fin (Fintype.card A) ≃ A) (e : Finset (Fin m) ≃ K)
    (x : A → A → Bits (Finset (Fin m))) {p k : ℕ}
    (hp : channels A (Fin m) ≤ 2^p) {E : Finset (Finset (Fin m))}
    (xs : VisitOrder E) (ys : VisitOrder (dual E)) (plan : TailPlan E k)

def tailPass (data : TailEvaluation.RankData (Fin m) A) : Option (Counted NumericRows) :=
  (numericTail xs e (Equiv.refl _) jo hp plan ys data (passWidth m)).map
    fun t => (⟨t.value,t.work+2*cutoffCost m⟩ : Counted NumericRows)

theorem tailPass_spec (hx : xs = supportOrder (Equiv.refl _) E)
    (hy : ys = supportOrder (Equiv.refl _) (dual E)) {y} (he : tailLayers E e (Equiv.refl _) jo x hp plan = some y) :
    ∃ t, tailPass jo e hp xs ys plan (TailEvaluation.rankData (cardOrder (Equiv.refl _)) x) = some t ∧
      t.value = NumericRows.ofRows (kernelLabels jo (Equiv.refl _) e) y ∧
      t.work ≤ passBudget m y.2.flatten.length y.2.length := by
  have hs : E.card ≤ 2^m := by simpa using Finset.card_le_univ E
  let w := passWidth m y.2.flatten.length
  have hm : m ≤ w := by unfold w passWidth; omega
  have hc : Nat.clog 2 (2*y.2.flatten.length+(E.card+1)) ≤ w :=
    (Nat.clog_mono_right 2 (Nat.add_le_add_left (Nat.add_le_add_right hs 1) _)).trans
      (Nat.le_add_left _ _)
  obtain ⟨t,ht,hv,hw⟩ := numericTail_spec xs e (Equiv.refl _) jo x hp plan ys (passWidth m) hx hy he hm hc
  refine ⟨⟨t.value,t.work+2*cutoffCost m⟩,by rw [tailPass,ht]; rfl,hv,?_⟩
  apply (Nat.add_le_add hw (Nat.mul_le_mul_left 2 (cutoffCost_le m))).trans
  calc
    _ ≤ (1+y.2.length+2*y.2.flatten.length+2^m)*(40*(w+1)^2) +
        2*((1+y.2.length+2*y.2.flatten.length+2^m)*(12*(w+1)^2)) := by
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left hs _))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by gcongr)))
    _ = _ := by unfold passBudget; unfold w; ring

end QLDPCEncoding.FastLine
