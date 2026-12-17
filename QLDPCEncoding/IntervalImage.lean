import QLDPCEncoding.PlaceInterval

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation
variable {K : Type} [DecidableEq K] {t : K → Task} {n : K → ℕ} {m L depth q : ℕ} {D : ℝ}
  (trees : ∀ i, EvalTree m L D (t i) (n i))
  (W : ∀ i, CompiledTree (t i))
  (P : ∀ i, Forward (trees i).boundary.up (W i).postBank.index.carrier)
  (issued : ∀ i, buildTree m L (n i) (t i) = some (W i))
  (hp : ∀ i, (W i).returnPass L (n i) = ⟨(trees i).boundary.dst.carrier,(P i).image⟩)

include issued hp in
theorem placeRow_spec {l : List K} {p : TableStep (BatchMemory trees) (Fin (3*q))}
    (hl : rowPlacement trees q depth l p) :
    placeRow W (fun i => ⟨_,(P i).image⟩) q depth l = some p.program.layers := by
  obtain ⟨hd,ks,he,⟨V,A,hv,ht,⟨o,rfl,hb⟩,⟨ha,hfit,hl⟩,_⟩,_⟩ := hl
  obtain ⟨hn,rfl⟩ := batchOrder_unique l o he
  have ev : V = fun i : l.toFinset => W i.val := funext fun i =>
    Option.some.inj ((hv i).symm.trans (issued i.val))
  subst V
  have hh : p.program.depth = A.layers.length := by
    change p.program.layers.length = _
    rw [hl,CNOT.embedLayers_depth]
  rw [show A.layers.length / 2 = depth by omega] at hb
  unfold batchLayers at hb
  rw [show (fun i : l.toFinset => (W i.val).returnPass L (n i.val)) =
    (fun i => ⟨(trees i.val).boundary.dst.carrier,(P i.val).image⟩) from
    funext (fun i => hp i.val)] at hb
  have eq := eq_of_heq (Sigma.mk.inj hb).2
  rw [placeRow,dif_pos hn,dif_pos ht,hl,← eq]

include issued hp in
theorem placeInterval_spec {bs : List (List K)} {layers}
    (h : TableStep.Trace (rowPlacement trees q depth) bs layers) :
    placeInterval W (fun i => ⟨_,(P i).image⟩) q depth bs = some layers := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [placeInterval,placeRow_spec trees W P issued hp h,ih]
    rfl

end QLDPCEncoding.AdditiveFFT.EvalTree

namespace QLDPCEncoding.AdditiveFFT
variable {K : Type} [DecidableEq K] {t : K → Task}

abbrev IntervalCode (t : K → Task) (q : ℕ) :=
  Σ X : Type, List (List (CNOT (AdditionWires X (FamilyOut t) (Fin (3*q)))))

def finishInterval (W : ∀ i, CompiledTree (t i)) (ps : BatchInputs W)
    (q depth : ℕ) (bs : List (List K)) : Option (IntervalCode t q) :=
  (placeInterval W ps q depth bs).map fun ls =>
    ⟨Σ i, (ps i).1,CNOT.embedLayers
      (Equiv.sumAssoc (Σ i, (ps i).1) (FamilyOut t) (Fin (3*q))).toEmbedding ls⟩

variable [Fintype K]

def compileInterval (m L : ℕ) (t : K → Task) (n : K → ℕ) (q depth : ℕ)
    (bs : List (List K)) : Option (IntervalCode t q) :=
  let cs := fun i => buildTree m L (n i) (t i)
  if h : ∀ i, (cs i).isSome = true then
    let W := fun i => (cs i).get (h i)
    finishInterval W (fun i => (W i).returnPass L (n i)) q depth bs
  else none

namespace EvalTree
variable {m L q depth : ℕ} {D : ℝ} {n : K → ℕ}
  (trees : ∀ i, EvalTree m L D (t i) (n i))

theorem IntervalPlacement.compiled {bs : List (List K)}
    {A : CleanAddition (batchMap trees) (Fin (3*q))}
    (h : IntervalPlacement trees q depth bs A) :
    compileInterval m L t n q depth bs = some ⟨Sources trees,A.layers⟩ := by
  obtain ⟨layers,ht,ha⟩ := h
  choose W issued matched using fun i => (trees i).buildTree_spec
  choose P _ _ _ hp using fun i => ascent (matched i)
  have he := placeInterval_spec trees W P issued hp ht
  unfold compileInterval
  rw [funext issued]
  simp only [Option.isSome_some,dif_pos,implies_true,Option.get_some]
  rw [funext hp,finishInterval,he,ha]
  rfl

end EvalTree
end QLDPCEncoding.AdditiveFFT
