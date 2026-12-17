import QLDPCEncoding.BatchLayers
import QLDPCEncoding.BankGates
import QLDPCEncoding.TreeBoundary
import QLDPCEncoding.TableStep

namespace QLDPCEncoding.AdditiveFFT.EvalTree
noncomputable section
open Finset
variable {m L B q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]
  {t : K → Task} {n : K → ℕ} (trees : ∀ i, EvalTree m L D (t i) (n i))

omit [DecidableEq K] in
/-- Each root can have a different remaining height, including zero.
The contraction estimate pays for *all* the transient tables in one
batch, even the scratch of combines at different levels. -/
theorem batchSpace (hδ : 0 < D/(16*m))
    (h : (∑ i, ((t i).volume : ℝ)) ≤ D/(16*m)*q) :
    (∑ i, 5 * (trees i).internal Task.volume) ≤ 3*q := by
  have he := (sum_le_sum (s := univ) fun i _ => (trees i).internalVolume).trans h
  rw [← mul_sum,mul_assoc,mul_left_comm] at he
  have hs := le_of_mul_le_mul_left he hδ
  rw [← mul_sum]
  have hn : 2*(∑ i, (trees i).internal Task.volume) ≤ q := by exact_mod_cast hs
  omega

abbrev Sources := Σ i, (trees i).boundary.dst.carrier

def batchMap : Bits (Sources trees) →ₗ[Bit] Bits (FamilyOut t) :=
  CleanAddition.blockMap fun i => (trees i).boundary.up

theorem batchCircuit (o : VisitOrder K) (hδ : 0 < D/(16*m))
    (h : (∑ i, ((t i).volume : ℝ)) ≤ D/(16*m)*q) (hn : ∀ i, n i ≤ B) :
    ∃ (W : ∀ i, CompiledTree (t i)) (A : CleanAddition (batchMap trees) (Σ i, (W i).postBank.index.carrier)),
    (∀ i, buildTree m L (n i) (t i) = some (W i)) ∧
      Fintype.card (Σ i, (W i).postBank.index.carrier) ≤ 3*q ∧
      A.layers.flatten.length = 2*(∑ i, (trees i).recombination) + ∑ i, (t i).volume ∧
      A.layers.length = 2*(B*combineDepth L)+1 ∧
      batchLayers o W n L (B*combineDepth L) = ⟨Sources trees,A.layers⟩ := by
  choose W issued matched using fun i => (trees i).buildTree_spec
  choose P hd hg hw hi using fun i => ascent (matched i)
  obtain ⟨Q,dq,gq,hq⟩ := Forward.parallelImage o P (B*combineDepth L)
    (fun i => (hd i).trans (Nat.mul_le_mul_right _ (hn i)))
  obtain ⟨A,ga,da,hl⟩ := Q.publishOrdered (outputOrder o t)
  refine ⟨W,A,issued,?_,?_,?_,?_⟩
  · simp only [Fintype.card_sigma]
    exact (sum_le_sum fun i _ => hw i).trans (batchSpace trees hδ h)
  · rw [ga,gq]
    simp only [hg,Fintype.card_sigma,Task.outputSize]
  · rw [da,dq]
  · have he : parallelReturn o (fun i => (W i).returnPass L (n i)) (B*combineDepth L) =
        ⟨Sources trees,Q.image⟩ := by
      rw [funext hi,hq]
      rfl
    rw [batchLayers,he,hl]
    rfl

open PrefixAllocation

/-- Retain the pre-placement circuit and the actual offsets used by the batch.
The address procedure accepts a numbering of the boundary memory. -/
def PlacedBatch {M : Type} [DecidableEq M] (q : ℕ) (ks : List K)
    (e : Sources trees ⊕ FamilyOut t ↪ M) (p : TableStep M (Fin (3*q))) : Prop :=
  ∃ (W : ∀ i, CompiledTree (t i)) (A : CleanAddition (batchMap trees) (Σ i, (W i).postBank.index.carrier)),
    (∀ i, buildTree m L (n i) (t i) = some (W i)) ∧
    total (fun i => Fintype.card (W i).postBank.index.carrier) ks ≤ 3*q ∧
    (∃ o : VisitOrder K, o.items = ks ∧
        batchLayers o W n L (A.layers.length/2) = ⟨Sources trees,A.layers⟩) ∧
    (∃ (ha : ∀ i, i ∈ ks)
        (ht : total (fun i => Fintype.card (W i).postBank.index.carrier) ks ≤ 3*q),
        p.program.layers = CNOT.embedLayers (TableStep.layout e
          (reserve _ (fun i => (W i).postBank.address) ks ha ht)) A.layers) ∧
    A.layers.flatten.length = p.program.gates ∧
    ∀ (w b : ℕ) (key : K ↪ ℕ) (num : M → Fin b),
      let sizes := fun i => Fintype.card (W i).postBank.index.carrier
      let ord := fun i => (W i).postBank.address
      let z := batchGates w sizes key ks b
        (A.layers.flatten.map (ends (name key sizes ord e num)))
      z.value = some (p.program.layers.flatten.map (ends (addr num))) ∧
      z.work ≤ gateBudget w ks.length p.program.gates

omit [Fintype K] in
/-- List addressed gates using only the generated bank orders, the named
boundary and the unplaced layers. The cost here covers the two lookups
after the symbolic records have been formed. -/
theorem PlacedBatch.generated {M : Type} [DecidableEq M] {ks : List K}
    {e : Sources trees ⊕ FamilyOut t ↪ M} {p : TableStep M (Fin (3*q))}
    (h : PlacedBatch trees q ks e p) (ha : ∀ i, i ∈ ks) :
    ∃ (W : ∀ i, CompiledTree (t i))
      (A : CleanAddition (batchMap trees) (Σ i, (W i).postBank.index.carrier)),
      (∀ i, buildTree m L (n i) (t i) = some (W i)) ∧
      (∃ o : VisitOrder K, o.items = ks ∧
        batchLayers o W n L (A.layers.length/2) = ⟨Sources trees,A.layers⟩) ∧
    A.layers.flatten.length = p.program.gates ∧
      total (fun i => (W i).postBank.order.items.length) ks ≤ 3*q ∧
      ∀ (w b : ℕ) (key : K ↪ ℕ) (num : M → Fin b),
        let banks := fun i => (W i).postBank
        let z := listBankGates banks key e num w ks A.layers
        let slots := total (fun i => (banks i).order.items.length) ks
        z.value = some (p.program.layers.flatten.map (ends (addr num))) ∧
        z.work ≤ BitListing.resolveBudget w p.program.gates A.layers.length
          (slots + p.program.gates + p.program.gates) + gateBudget w ks.length p.program.gates := by
  obtain ⟨W,A,issued,space,hl,_,hg,hp⟩ := h
  refine ⟨W,A,issued,hl,hg,by simpa only [WireOrder.length] using space,?_⟩
  intro w b key num
  obtain ⟨hv,hw⟩ := listBankGates_spec (fun i => (W i).postBank) key e num w ks ha A.layers
  obtain ⟨ev,ew⟩ := hp w b key num
  refine ⟨hv.trans ev,?_⟩
  rw [hg] at hw
  simp only [WireOrder.length]
  exact hw.trans (Nat.add_le_add_left ew _)

theorem batchStep {M : Type} [DecidableEq M]
    (ks : List K) (hks : ks.Nodup) (ha : ∀ i, i ∈ ks)
    (e : Sources trees ⊕ FamilyOut t ↪ M)
    (hδ : 0 < D/(16*m)) (h : (∑ i, ((t i).volume : ℝ)) ≤ D/(16*m)*q)
    (hn : ∀ i, n i ≤ B) :
    ∃ p : TableStep M (Fin (3*q)), p.effect = TableStep.write e (batchMap trees) ∧
      p.program.gates = 2*(∑ i, (trees i).recombination) + ∑ i, (t i).volume ∧
      p.program.depth = 2*(B*combineDepth L)+1 ∧ PlacedBatch trees q ks e p := by
  obtain ⟨W,A,issued,w,g,d,hl⟩ := batchCircuit trees ⟨ks,hks,ha⟩ hδ h hn
  let sizes := fun i => Fintype.card (W i).postBank.index.carrier
  have ht : PrefixAllocation.total sizes ks ≤ 3*q := by
    have hp : ks.Perm (univ : Finset K).toList :=
      (List.perm_ext_iff_of_nodup hks (nodup_toList _)).mpr (by simp [ha])
    unfold PrefixAllocation.total
    rw [(hp.map sizes).sum_eq]
    rw [Fintype.card_sigma] at w
    simpa [sizes] using w
  let u := PrefixAllocation.reserve sizes (fun i => (W i).postBank.address) ks ha ht
  obtain ⟨hg,hd⟩ := TableStep.reserveCost e u A
  refine ⟨TableStep.reserve e u A,rfl,hg.trans g,hd.trans d,W,A,issued,ht,?_,⟨ha,ht,rfl⟩,hg.symm,?_⟩
  · refine ⟨⟨ks,hks,ha⟩,rfl,?_⟩
    rw [show A.layers.length / 2 = B*combineDepth L by omega]
    exact hl
  intro width b key num
  rw [hg]
  exact batchGates_spec width sizes key (fun i => (W i).postBank.address)
    ks hks ha ht e num A

end
end QLDPCEncoding.AdditiveFFT.EvalTree
