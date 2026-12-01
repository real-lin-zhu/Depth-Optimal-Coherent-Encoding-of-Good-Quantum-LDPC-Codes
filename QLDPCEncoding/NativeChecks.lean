import QLDPCEncoding.LabelledFaces
import QEC.Coding.CSS.ParityChecks

/-!
# Literal native checks on labelled faces

A check is the pullback of a tensor word at one address in one of the
four views. Opposite check types have zero pairing by summing along the
direction whose view is unchanged. The label sum retains multiplicity.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {A B G : Type*} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq G]

variable (L : PairedLabels A G) (R : PairedLabels B G)

private def view (l r : Bool) : Equiv.Perm (Face A B G) :=
  ⟨L.corner R l r, L.corner R l r, L.corner_involutive R l r, L.corner_involutive R l r⟩

private theorem corner_comp (l r l' r' : Bool) (p : Face A B G) :
    L.corner R l r (L.corner R l' r' p) = L.corner R (l ^^ l') (r ^^ r') p := by
  rcases p with ⟨a, b, g⟩
  cases l <;> cases r <;> cases l' <;> cases r' <;>
    simp [PairedLabels.corner, L.involutive a, R.involutive b, L.generator_inverse,
      R.generator_inverse, mul_assoc]

/-- One original tensor check with its literal address and orientation. -/
def cornerCheck (l r : Bool) (g : G) (u : Bits A) (v : Bits B) : Bits (Face A B G) :=
  fun p =>
    let q := L.corner R l r p
    if q.2.2 = g then u q.1 * v q.2.1 else 0

theorem cornerCheck_weight_le (l r : Bool) (g : G) (u : Bits A) (v : Bits B) :
    HammingWeight (cornerCheck L R l r g u v) ≤ Fintype.card A * Fintype.card B := by
  classical
  let pos : (A × B) ↪ Face A B G :=
    (Function.Embedding.mk (fun p : A × B => (p.1, p.2, g)) (by
      intro a b h
      exact congrArg (fun p : Face A B G => (p.1, p.2.1)) h)).trans
      (view L R l r).symm.toEmbedding
  have hsub : hammingSupport (cornerCheck L R l r g u v) ⊆ Finset.univ.map pos := by
    intro p hp
    let q := view L R l r p
    have hq : q.2.2 = g := by
      by_contra hn
      have hz : cornerCheck L R l r g u v p = 0 := if_neg hn
      simp [hammingSupport, hz] at hp
    have he : (q.1, q.2.1, g) = q := by
      rcases q with ⟨a, b, h⟩
      simp_all
    exact Finset.mem_map.mpr ⟨(q.1, q.2.1), Finset.mem_univ _,
      show (view L R l r).symm (q.1, q.2.1, g) = p by rw [he]; exact (view L R l r).symm_apply_apply p⟩
  simpa using Finset.card_le_card hsub

private theorem pairing_base_left (x y : G) (u U : Bits A) (v V : Bits B)
    (hV : wordPairing v V = 0) :
    wordPairing (cornerCheck L R false false x u v) (cornerCheck L R true false y U V) = 0 := by
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type] at hV ⊢
  have ht (a : A) (b : B) (g : G) :
      cornerCheck L R false false x u v (a, b, g) * cornerCheck L R true false y U V (a, b, g) =
        if g = x then (if L.generator a * x = y then u a * U (L.inverse a) else 0) *
          (v b * V b) else 0 := by
    by_cases hg : g = x
    · subst g
      by_cases ha : L.generator a * x = y <;>
        simp [cornerCheck, PairedLabels.corner, ha, mul_comm, mul_assoc, mul_left_comm]
    · simp [cornerCheck, PairedLabels.corner, hg]
  simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, hV, mul_zero,
    Finset.sum_const_zero]

private theorem pairing_base_right (x y : G) (u U : Bits A) (v V : Bits B)
    (hU : wordPairing u U = 0) :
    wordPairing (cornerCheck L R false false x u v) (cornerCheck L R false true y U V) = 0 := by
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type] at hU ⊢
  rw [Finset.sum_comm]
  have ht (a : A) (b : B) (g : G) :
      cornerCheck L R false false x u v (a, b, g) * cornerCheck L R false true y U V (a, b, g) =
        if g = x then (if x * R.generator b = y then v b * V (R.inverse b) else 0) *
          (u a * U a) else 0 := by
    by_cases hg : g = x
    · subst g
      by_cases hb : x * R.generator b = y <;>
        simp [cornerCheck, PairedLabels.corner, hb, mul_comm, mul_assoc, mul_left_comm]
    · simp [cornerCheck, PairedLabels.corner, hg]
  simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, hU, mul_zero,
    Finset.sum_const_zero]

/-- The four labelled classes give commuting literal CSS checks once
the two constituent pairs are dual. -/
theorem cornerCheck_orthogonal (i j : Bool) (x y : G)
    (u U : Bits A) (v V : Bits B) (hU : wordPairing u U = 0) (hV : wordPairing v V = 0) :
    wordPairing (cornerCheck L R i i x u v) (cornerCheck L R (!j) j y U V) = 0 := by
  have hchange (u₀ u₁ v₀ v₁ : Bool) :
      wordPairing (cornerCheck L R u₀ u₁ x u v) (cornerCheck L R v₀ v₁ y U V) =
        wordPairing (cornerCheck L R (u₀ ^^ i) (u₁ ^^ i) x u v)
          (cornerCheck L R (v₀ ^^ i) (v₁ ^^ i) y U V) := by
    simp only [wordPairing_apply, dotProduct]
    rw [← Equiv.sum_comp (view L R i i)]
    apply Finset.sum_congr rfl
    intro p _
    have hv : view L R i i p = L.corner R i i p := rfl
    simp only [cornerCheck, hv, corner_comp]
  rw [hchange]
  cases i <;> cases j
  · exact pairing_base_left L R x y u U v V hV
  · exact pairing_base_right L R x y u U v V hU
  · exact pairing_base_right L R x y u U v V hU
  · exact pairing_base_left L R x y u U v V hV

end

end QLDPCEncoding
