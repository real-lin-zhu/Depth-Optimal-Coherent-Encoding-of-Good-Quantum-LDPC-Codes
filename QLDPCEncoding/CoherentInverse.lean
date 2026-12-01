import QLDPCEncoding.CompileInverse
import QLDPCEncoding.Quantum

/-!
# Coherent interpretation of the inverse circuit

The compiled matchings act on the input, target and borrowed-bank wires.
The binary proof determines their phase-free action on the entire
computational basis, including in the presence of a reference register.
-/

namespace QLDPCEncoding.CNOTProgram

variable {I J : Type} [DecidableEq J]

abbrev Wires (I J : Type) := I ⊕ (J ⊕ (J ⊕ J))

/-- The four register words, read at their physical wire labels. -/
def stateEquiv : Bits (Wires I J) ≃ WorkState I J where
  toFun x := (fun i => x (.inl i), fun j => x (.inr (.inl j)),
    fun j => x (.inr (.inr (.inl j))), fun j => x (.inr (.inr (.inr j))))
  invFun w := Sum.elim w.1 (Sum.elim w.2.1 (Sum.elim w.2.2.1 w.2.2.2))
  left_inv x := by
    funext i
    rcases i with i | j | a | b <;> rfl
  right_inv := by rintro ⟨x, y, a, b⟩; rfl

/-- The reversible basis action on the physically distinct circuit wires. -/
def wirePermutation [Fintype J] (p : CNOTProgram I J) : Equiv.Perm (Bits (Wires I J)) :=
  stateEquiv.trans (({
    toFun := run p
    invFun := run p.reverse
    left_inv := run_reverse_run p
    right_inv := fun s => by simpa only [List.reverse_reverse] using run_reverse_run p.reverse s
  } : Equiv.Perm (WorkState I J)).trans stateEquiv.symm)

private def shearPermutation (W : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J) :
    Equiv.Perm (Bits (Wires I J)) :=
  let shear (s : WorkState I J) : WorkState I J := (s.1, s.2.1 + M.symm (W s.1), s.2.2)
  let hinv : Function.Involutive shear := by
    rintro ⟨x, y, w⟩
    simp [shear, add_assoc, binary_add_self]
  stateEquiv.trans ((⟨shear, shear, hinv, hinv⟩ : Equiv.Perm (WorkState I J)).trans stateEquiv.symm)

/-- The forward inverse circuit equals the ideal inverse shear on the
joint Hilbert space. Both work banks and the reference keep their correlations. -/
theorem inverseAdder_withReference {R : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    (M N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J)
    (U : SparseLayers J J) (V : SparseLayers I J) (j : ℕ)
    (hU : U.linear = N.toLinearMap * M.toLinearMap)
    (hV : V.linear = N.toLinearMap.comp W)
    (hperiod : U.linear ^ (2 ^ j : ℕ) = 1) :
    coherent (withReference (wirePermutation (inverseAdder U V (2 ^ j))) R) =
      coherent (withReference (shearPermutation W M) R) := by
  apply coherent_reference_ext
  intro x
  rcases hx : stateEquiv (I := I) (J := J) x with ⟨input, target, work⟩
  change stateEquiv.symm (run (inverseAdder U V (2 ^ j)) (stateEquiv x)) =
    stateEquiv.symm ((stateEquiv x).1, (stateEquiv x).2.1 + M.symm (W (stateEquiv x).1),
      (stateEquiv x).2.2)
  rw [hx, run_inverseAdder_exact M N W U V j hU hV hperiod]

end QLDPCEncoding.CNOTProgram
