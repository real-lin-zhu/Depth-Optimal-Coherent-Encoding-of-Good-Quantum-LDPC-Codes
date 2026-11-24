import QLDPCEncoding.CompileInverse

/-!
# Borrowing inside the code block

Each pair of lines contains an active line with input and target registers
and a second line that supplies both work banks. The first pass restores the
other line before their roles are exchanged.
-/

namespace QLDPCEncoding

open CNOTProgram

variable {I J : Type*} [DecidableEq J]

abbrev LinePair (I J : Type*) := Bool → Bits (I ⊕ J)

/-- Pick two disjoint banks from the other line if their combined width fits. -/
noncomputable def borrowLayout [Fintype I] [Fintype J]
    (h : 2 * Fintype.card J ≤ Fintype.card I + Fintype.card J) :
    Bool × J ↪ I ⊕ J :=
  (Function.Embedding.nonempty_of_card_le (by simpa using h)).some

/-- Interpret the four-register circuit on a pair of lines, returning all
wires, including those outside the borrowed banks. -/
noncomputable def runOnPair (p : CNOTProgram I J) (e : Bool × J ↪ I ⊕ J)
    (active : Bool) (s : LinePair I J) : LinePair I J := by
  classical
  let w₀ : Bits J := fun j => s (!active) (e (false, j))
  let w₁ : Bits J := fun j => s (!active) (e (true, j))
  let r := run p (s active ∘ Sum.inl, s active ∘ Sum.inr, w₀, w₁)
  exact fun side i =>
    if side = active then Sum.elim r.1 r.2.1 i
    else if hi : i ∈ Set.range e then
      let k := hi.choose
      if k.1 then r.2.2.2 k.2 else r.2.2.1 k.2
    else s side i

def updatedLine (W : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J)
    (s : Bits (I ⊕ J)) : Bits (I ⊕ J) :=
  Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr + M.symm (W (s ∘ Sum.inl)))

theorem runOnPair_of_restoring (p : CNOTProgram I J) (e : Bool × J ↪ I ⊕ J)
    (active : Bool) (s : LinePair I J) (W : Bits I →ₗ[Bit] Bits J)
    (M : Bits J ≃ₗ[Bit] Bits J)
    (hrun : ∀ x y w, run p (x, y, w) = (x, y + M.symm (W x), w)) :
    runOnPair p e active s = fun side =>
      if side = active then updatedLine W M (s side) else s side := by
  classical
  funext side i
  dsimp only [runOnPair]
  rw [hrun]
  by_cases ha : side = active
  · subst side
    simp [updatedLine]
  · have hside : side = !active := by cases side <;> cases active <;> simp_all
    simp only [ha, if_false]
    by_cases hi : i ∈ Set.range e
    · rw [dif_pos hi]
      rcases hchoose : hi.choose with ⟨tag, j⟩
      have he : e (tag, j) = i := by simpa only [hchoose] using hi.choose_spec
      cases tag <;> simp [hchoose, he, hside]
    · rw [dif_neg hi]

theorem paired_inverse_addition [Fintype J]
    (M N : Bits J ≃ₗ[Bit] Bits J) (W : Bits I →ₗ[Bit] Bits J)
    (U : SparseLayers J J) (V : SparseLayers I J) (j : ℕ)
    (hU : U.linear = N.toLinearMap * M.toLinearMap)
    (hV : V.linear = N.toLinearMap.comp W)
    (hperiod : U.linear ^ (2 ^ j : ℕ) = 1)
    (e : Bool × J ↪ I ⊕ J) (s : LinePair I J) :
    runOnPair (inverseAdder U V (2 ^ j)) e true
        (runOnPair (inverseAdder U V (2 ^ j)) e false s) =
      fun side => updatedLine W M (s side) := by
  have hr := run_inverseAdder_exact M N W U V j hU hV hperiod
  rw [runOnPair_of_restoring _ _ _ _ _ _ hr, runOnPair_of_restoring _ _ _ _ _ _ hr]
  funext side
  cases side <;> simp

end QLDPCEncoding
