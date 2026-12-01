import QLDPCEncoding.CutRank
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# From an XOR signal separator to a rank cut

The signal values give the linear map computed at every input, XOR
gate and output terminal. Their dependency levels certify acyclicity.
The cut outputs are determined by the deleted signals when all inputs
outside the chosen components and separator are fixed to zero.
-/

namespace QLDPCEncoding

noncomputable section

structure XorSignalCircuit (I O V : Type) where
  input : I ↪ V
  output : O ↪ V
  dependency : V → Finset V
  level : V → ℕ
  earlier : ∀ v u, u ∈ dependency v → level u < level v
  fanin : ∀ v, (dependency v).card ≤ 2
  value : V → (Bits I →ₗ[Bit] Bit)
  input_value : ∀ i, value (input i) = LinearMap.proj i
  gate_value : ∀ v ∉ Set.range input, value v = ∑ u ∈ dependency v, value u

namespace XorSignalCircuit

variable {I O V : Type} (C : XorSignalCircuit I O V)

def outputMap : Bits I →ₗ[Bit] Bits O := LinearMap.pi fun j => C.value (C.output j)

def signalGraph : SimpleGraph V where
  Adj u v := u ∈ C.dependency v ∨ v ∈ C.dependency u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => Nat.lt_irrefl _ (C.earlier v v (h.elim id id))⟩

/-- A union of components after deleting `removed` has no crossing edge
between the surviving vertices. -/
def Separates (chosen removed : Finset V) : Prop :=
  ∀ u ∈ chosen, u ∉ removed → ∀ v ∉ chosen, v ∉ removed → ¬ C.signalGraph.Adj u v

variable [Fintype I] [Fintype O] [DecidableEq V] [DecidableEq I]

def cutInputs (chosen removed : Finset V) : Finset I :=
  Finset.univ.filter fun i => C.input i ∈ chosen ∨ C.input i ∈ removed

def cutOutputs (chosen : Finset V) : Finset O := Finset.univ.filter fun j => C.output j ∈ chosen

private def removedSignalMap (chosen removed : Finset V) : Bits (C.cutInputs chosen removed) →ₗ[Bit] Bits removed :=
  LinearMap.pi fun v => (C.value v).comp (extendWord (C.cutInputs chosen removed))

private theorem zero_outside_components (chosen removed : Finset V) (hsep : C.Separates chosen removed)
    (x : Bits (C.cutInputs chosen removed)) (hx : C.removedSignalMap chosen removed x = 0) :
    ∀ v ∉ chosen, v ∉ removed → C.value v (extendWord (C.cutInputs chosen removed) x) = 0 := by
  let inputWord := extendWord (C.cutInputs chosen removed) x
  have hzero (v : V) (hv : v ∈ removed) : C.value v inputWord = 0 := congrFun hx ⟨v, hv⟩
  have hl : ∀ n : ℕ, ∀ v, C.level v = n → v ∉ chosen → v ∉ removed → C.value v inputWord = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v he hv hv'
      by_cases hinput : v ∈ Set.range C.input
      · obtain ⟨i, rfl⟩ := hinput
        rw [C.input_value]
        have hn : i ∉ C.cutInputs chosen removed := by simp [cutInputs, hv, hv']
        exact dif_neg hn
      · rw [C.gate_value v hinput, LinearMap.sum_apply]
        apply Finset.sum_eq_zero
        intro u hu
        by_cases hdeleted : u ∈ removed
        · exact hzero u hdeleted
        · have hout : u ∉ chosen := fun hchosen => hsep u hchosen hdeleted v hv hv' (Or.inl hu)
          exact ih (C.level u) ((C.earlier v u hu).trans_le he.le) u rfl hout hdeleted
  exact fun v hv hv' => hl (C.level v) v rfl hv hv'

/-- The separator's cardinality bounds the rank of the physical cut. -/
theorem cutRank_le_removed (chosen removed : Finset V) (hsep : C.Separates chosen removed) :
    cutRank C.outputMap (C.cutInputs chosen removed) (C.cutOutputs chosen) ≤ removed.card := by
  let T := cutMap C.outputMap (C.cutInputs chosen removed) (C.cutOutputs chosen)
  let R := C.removedSignalMap chosen removed
  have hker : R.ker ≤ T.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext j
    have hj : C.output j.val ∉ chosen := fun h => j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases hd : C.output j.val ∈ removed
    · exact congrFun (LinearMap.mem_ker.mp hx) ⟨C.output j.val, hd⟩
    · exact C.zero_outside_components chosen removed hsep x (LinearMap.mem_ker.mp hx) _ hj hd
  have hf := Submodule.finrank_mono hker
  have ht := T.finrank_range_add_finrank_ker
  have hr := R.finrank_range_add_finrank_ker
  have hb := Submodule.finrank_le R.range
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hb
  change Module.finrank Bit T.range ≤ removed.card
  omega

end XorSignalCircuit

end

end QLDPCEncoding
