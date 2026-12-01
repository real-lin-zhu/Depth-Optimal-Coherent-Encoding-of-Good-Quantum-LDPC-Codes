import QLDPCEncoding.CNOTTranspose

/-!
# Coherent action of the emitted CNOT lists

Each addressed gate is an involution. The resulting basis permutation
and its extension with a reference give the same transposed shear on
arbitrary superpositions as on computational basis states.
-/

namespace QLDPCEncoding

namespace CNOT

variable {W : Type*} [DecidableEq W]

@[simp] theorem apply_apply (g : CNOT W) (x : Bits W) : g.apply (g.apply x) = x := by
  funext i
  by_cases h : g.target = i
  · subst i
    simp [apply, g.distinct.symm, add_assoc, bit_add_self]
  · simp [apply, h]

theorem run_reverse_run (gates : List (CNOT W)) (x : Bits W) :
    run gates.reverse (run gates x) = x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, run_append]
    change run [g] (run gs.reverse (run gs (g.apply x))) = x
    rw [ih]
    exact apply_apply g x

/-- The positive computational-basis action of a list of addressed CNOTs. -/
def runPermutation (gates : List (CNOT W)) : Equiv.Perm (Bits W) where
  toFun := run gates
  invFun := run gates.reverse
  left_inv := run_reverse_run gates
  right_inv x := by simpa only [List.reverse_reverse] using run_reverse_run gates.reverse x

end CNOT

namespace CNOTProgram

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem emitted_permutation (p : CNOTProgram I J) :
    CNOT.runPermutation p.emit.flatten = wirePermutation p :=
  Equiv.ext (run_emit p)

noncomputable def transposedShearPermutation (S : Bits I →ₗ[Bit] Bits J) :
    Equiv.Perm (Bits (Wires I J)) :=
  let update (s : WorkState I J) : WorkState I J :=
    (s.1 + transpose S s.2.1, s.2.1, s.2.2)
  let h : Function.Involutive update := by
    rintro ⟨x, y, w⟩
    simp [update, add_assoc, binary_add_self]
  stateEquiv.trans ((⟨update, update, h, h⟩ : Equiv.Perm (WorkState I J)).trans stateEquiv.symm)

/-- The transposed physical circuit restores both work banks coherently,
including their correlations with a reference. -/
theorem run_transpose_withReference {R : Type} [Fintype R] [DecidableEq R]
    (p : CNOTProgram I J) (S : Bits I →ₗ[Bit] Bits J)
    (h : ∀ x y w, run p (x, y, w) = (x, y + S x, w)) :
    coherent (withReference (CNOT.runPermutation (CNOT.transposeLayers p.emit).flatten) R) =
      coherent (withReference (transposedShearPermutation S) R) := by
  apply coherent_reference_ext
  intro z
  apply (stateEquiv (I := I) (J := J)).injective
  let s := stateEquiv (I := I) (J := J) z
  change stateEquiv (CNOT.run (CNOT.transposeLayers p.emit).flatten z) =
    stateEquiv (stateEquiv.symm (s.1 + transpose S s.2.1, s.2.1, s.2.2))
  rw [Equiv.apply_symm_apply]
  exact run_transpose_emit p S h z

end CNOTProgram

end QLDPCEncoding
