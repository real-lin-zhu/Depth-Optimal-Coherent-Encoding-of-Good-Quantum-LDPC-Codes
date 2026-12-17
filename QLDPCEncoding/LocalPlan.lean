import QLDPCEncoding.LocalMatrixCircuit
import QLDPCEncoding.ParallelLineCircuit
import QLDPCEncoding.WireOrder

namespace QLDPCEncoding

/-- One fixed local label circuit, independent of the truncation parameter. -/
structure LocalPlan {A : Type} [Fintype A] [DecidableEq A] (M : (Matrix A A Bit)ˣ) where
  gates : List (CNOT A)
  count : gates.length ≤ Fintype.card A * Fintype.card A
  run : ∀ x : Bits A, CNOT.run gates x = M.val.mulVec x

namespace LocalPlan
variable {A K W : Type} [Fintype A] [DecidableEq A] {M : (Matrix A A Bit)ˣ}

theorem exists_plan (N : (Matrix A A Bit)ˣ) : Nonempty (LocalPlan N) := by
  obtain ⟨g,h,r⟩ := exists_localMatrixCircuit N.val ⟨N,rfl⟩
  exact ⟨⟨g,h,r⟩⟩

def spread (c : LocalPlan M) (o : VisitOrder K) (place : K × A ≃ W) :=
  CNOT.embedLayers place.toEmbedding (CNOT.parallelOn o.items (c.gates.map fun g => [g]))

theorem spread_spec [Fintype K] [DecidableEq K] [DecidableEq W]
    (c : LocalPlan M) (o : VisitOrder K) (place : K × A ≃ W)
    (T : Module.End Bit (Bits W))
    (hT : ∀ (x : Bits W) k a, T x (place (k, a)) = M.val.mulVec (fun j => x (place (k, j))) a) :
    let layers := c.spread o place
    CNOT.ValidLayers layers ∧ CNOT.linearRun layers.flatten = T ∧
      layers.flatten.length ≤ Fintype.card K * (Fintype.card A * Fintype.card A) ∧
      layers.length ≤ Fintype.card A * Fintype.card A := by
  let singles := c.gates.map fun gate => [gate]
  let layers := CNOT.parallelOn o.items singles
  have hv : CNOT.ValidLayers singles := by
    intro l hl
    obtain ⟨gate, _, rfl⟩ := List.mem_map.mp hl
    simp
  have hflat (gs : List (CNOT A)) : (gs.map fun gate => [gate]).flatten = gs := by
    induction gs with
    | nil => rfl
    | cons gate rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  have hf : singles.flatten = c.gates := hflat c.gates
  unfold spread
  refine ⟨CNOT.embedLayers_valid _ (CNOT.parallelOn_valid _ o.unique hv), ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    rw [CNOT.linearRun_apply]
    funext w
    obtain ⟨⟨k,a⟩,rfl⟩ := place.surjective w
    have hplace := congrFun (CNOT.run_embedLayers_equiv place layers x) (k,a)
    have hrun := congrFun (CNOT.run_parallelOn _ o.unique o.all singles (x ∘ place) k) a
    rw [hf,c.run] at hrun
    exact hplace.trans (hrun.trans (hT x k a).symm)
  · have hl : o.items.length = Fintype.card K := (AdditiveFFT.WireOrder.labels o).length
    rw [CNOT.embedLayers_gateCount,CNOT.parallelOn_gateCount,hl,hf]
    exact Nat.mul_le_mul_left _ c.count
  · rw [CNOT.embedLayers_depth,CNOT.parallelOn_depth,List.length_map]
    exact c.count

end LocalPlan
end QLDPCEncoding
