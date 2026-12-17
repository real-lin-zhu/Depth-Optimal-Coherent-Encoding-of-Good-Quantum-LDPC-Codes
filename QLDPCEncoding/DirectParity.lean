import QLDPCEncoding.NumberedCopies

namespace QLDPCEncoding.CleanAddition
open QEC.Coding BorrowedReadout
variable {I J W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
    [Fintype I] [Fintype J] [Fintype W] [IsEmpty W]
    {T : Bits I →ₗ[Bit] Bits J} (D : CleanAddition T W)

theorem directRun (y : Bits J) (x : Bits I) :
    CNOT.run (backwards D).flatten (additionWord y x 0) =
      additionWord y (x + transpose T y) 0 := by
  let e := exchange (I := I) (J := J) (W := W)
  have ha := CNOT.run_embed e.toEmbedding (CNOT.transposeLayers D.layers).flatten
    (additionWord y x (0 : Bits W))
  have he : additionWord y x (0 : Bits W) ∘ e.toEmbedding = additionWord x y 0 := by
    funext p
    rcases p with i | j | w <;> rfl
  rw [he, ← CNOT.linearRun_apply (CNOT.transposeLayers D.layers).flatten,
    ← CNOT.transpose_linearRun_layers] at ha
  have ht : transpose (CNOT.linearRun D.layers.flatten) (additionWord x y 0) =
      additionWord (x + transpose T y) y 0 := by
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero_iff.mp
    intro z
    let a : Bits I := fun i => z (.inl i)
    let b : Bits J := fun j => z (.inr (.inl j))
    have hz : z = additionWord a b 0 := by
      funext p
      rcases p with i | j | w
      · rfl
      · rfl
      · exact isEmptyElim w
    rw [sub_dotProduct,sub_eq_zero,hz]
    change wordPairing _ _ = wordPairing _ _
    rw [wordPairing_wordLinearMapTranspose,CNOT.linearRun_apply,D.run]
    have hp := wordPairing_wordLinearMapTranspose T y a
    simp [wordPairing_apply,dotProduct,AdditionWires,additionWord,mul_add,add_mul,
      Finset.sum_add_distrib] at hp ⊢
    rw [hp]
    abel
  rw [ht] at ha
  unfold backwards
  rw [CNOT.flatten_embedLayers]
  funext p
  obtain ⟨u,rfl⟩ := e.surjective p
  exact (congrFun ha u).trans (by rcases u with i | j | w <;> rfl)

def directTranspose : CleanAddition (transpose T) W :=
  ⟨backwards D,CNOT.embedLayers_valid _ (CNOT.transposeLayers_valid D.valid),directRun D⟩

theorem directCost :
    D.directTranspose.layers.length = D.layers.length ∧
    D.directTranspose.layers.flatten.length = D.layers.flatten.length := by
  simp only [directTranspose,backwards,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth,
    CNOT.transposeLayers_gateCount,CNOT.transposeLayers_depth,and_self]

end QLDPCEncoding.CleanAddition
