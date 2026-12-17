import QLDPCEncoding.DyadicRows

namespace QLDPCEncoding.FastLine
open TailProjection DegreeCorrection

variable {I : Type} [Fintype I] [DecidableEq I] (o : VisitOrder I)

def correctionRows (a l p h : TailImage I) :=
  let w := sumRows (unitRows o) (thenRows o l a)
  let v := thenRows o w p
  let e := sumRows w (thenRows o v a)
  sumRows (sumRows l v) (thenRows o e h)

def seedRows (a l h : TailImage I) (j k : ℕ) :=
  correctionRows o a l (dyadicRows o a (j+k)) h

def recursiveRows (a l h b : TailImage I) (k : ℕ) :=
  correctionRows o a l (thenRows o (dyadicRows o (thenRows o b a) k) b) h

variable (F : ℕ → Submodule Bit (Bits I)) (U : Bits I ≃ₗ[Bit] Bits I)
  (L H : Endomorphism I) (a₀ z : ℕ)
  (hl : ∀ x, x + U (L x) ∈ F a₀) (hh : ∀ x ∈ F (a₀+z), H x = U.symm x)
  {u l h : Cost} {a c d : TailImage I}
  (cu : Issued a U.toLinearMap u) (cl : Issued c L l) (ch : Issued d H h)

include hl hh cu cl ch in
theorem correctionRows_spec {r : TailImage I} (P : Endomorphism I) (p : Cost)
    (cp : Issued r P p) (hp : Raises F (1 + U.toLinearMap * P) z) :
    Issued (correctionRows o a c r d) U.symm.toLinearMap
      (correctionCost (Fintype.card I) u l p h) := by
  let w := 1 + U.toLinearMap * L
  let v := P * w
  let e := w + U.toLinearMap * v
  have he : U.symm.toLinearMap = L + v + H * e := by
    apply LinearMap.ext
    intro x
    exact (exactCorrection F U P H a₀ z hp hh x (L x) (hl x)).2
  rw [he]
  have cw := (issuedUnit o).plus (cl.thenDo cu o)
  have cv := cw.thenDo cp o
  exact (cl.plus cv).plus ((cw.plus (cv.thenDo cu o)).thenDo ch o)

include hl cu cl ch in
theorem generatedBranches (k : ℕ) (hhigh : ∀ x ∈ F (a₀+2^(k+1)), H x = U.symm x) :
    let n := Fintype.card I
    let z := 2^(k+1)
    (∀ j : ℕ, Raises F (1 + U.toLinearMap ^ (2 ^ j : ℕ)) 1 →
      Issued (seedRows o a c d j k) U.symm.toLinearMap
        (correctionCost n u l (u.power n (2^j*z)) h)) ∧
    (∀ (B : Endomorphism I) (b : Cost) (r : TailImage I), Issued r B b →
      Raises F (1 + U.toLinearMap * B) 1 →
      Issued (recursiveRows o a c d r k) U.symm.toLinearMap
        (correctionCost n u l (((b.thenDo u n).power n z).thenDo b n) h)) := by
  intro n z
  constructor
  · intro j hb
    rw [show 2^j*z = 2^(j+k+1) by unfold z; rw [← pow_add, Nat.add_assoc]]
    apply correctionRows_spec o F U L H a₀ _ hl hhigh cu cl ch _ _ (cu.power o (j+k))
    rw [Nat.add_assoc j k 1, pow_add 2 j]
    exact periodTrial F _ (Nat.two_pow_pos j) hb (k+1)
  · intro B b r cb hb
    exact correctionRows_spec o F U L H a₀ _ hl hhigh cu cl ch _ _
      (((cb.thenDo cu o).power o k).thenDo cb o) (lifted F _ _ hb (k+1)).2

end QLDPCEncoding.FastLine
