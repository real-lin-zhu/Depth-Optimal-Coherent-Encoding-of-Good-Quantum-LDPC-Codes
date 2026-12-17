import QLDPCEncoding.CachedPass

namespace QLDPCEncoding.AdditiveFFT
open EvalTree

def CompiledTree.visits : {t : Task} → (a : CompiledTree t) → VisitIndex a.frontier.order
  | _, .leaf _ => VisitIndex.localIndex _
  | _, .split s cs => VisitIndex.join (VisitIndex.localIndex s.visit)
      (p := fun i => (cs i).frontier.order) (fun i => visits (cs i))

variable {K : Type} [Fintype K] [DecidableEq K] {t : K → Task} {q : ℕ}

def Bank.indexed (key : WireOrder K) (f : K → Bank) : Bank :=
  ⟨⟨Σ i, (f i).index.carrier⟩,WireOrder.family key fun i => (f i).order⟩

def assembleIndexedLevel (m L B k q : ℕ) (t : K → Task) (o : VisitOrder K)
    (u : VisitIndex o) (key : WireOrder K)
    (cs : ∀ i, Option (CompiledTree (t i))) : Option (Σ c : LevelCode t q, VisitIndex c.next.order) :=
  if h : VisitIndex.complete o cs then
    let W := fun i => (cs i).get ((VisitIndex.complete_iff _ _).mp h i)
    let bs := (packTasks o t m k q).value.2
    (finishInterval W (u.cache fun i => (W i).cachedReturn L B) q (B*combineDepth L) bs).map fun post =>
      ⟨⟨Bank.indexed key (fun i => (W i).preBank),
        parallelPrepare o (u.cache fun i => (W i).cachedPrepare L B) (B*(12*(10*L+1)+12)),
        CompiledFrontier.join o (fun i => (W i).frontier),post⟩,
       u.join (p := fun i => (W i).frontier.order) fun i => (W i).visits⟩
  else none


def indexedLevel (m L B k q : ℕ) (t : K → Task) (o : VisitOrder K)
    (u : VisitIndex o) (key : WireOrder K) :=
  assembleIndexedLevel m L B k q t o u key (u.cache fun i => cachedTree m L B (t i))

theorem indexedLevel_eq (m L B k q : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :
    (indexedLevel m L B k q t o u u.labels).map Sigma.fst = compileLevel m L B k q t o := by
  rw [u.labels_eq]
  simp only [indexedLevel,VisitIndex.cache_eq,cachedTree_eq]
  unfold assembleIndexedLevel compileLevel
  simp only [VisitIndex.complete_iff,VisitIndex.cache_eq,CompiledTree.cachedReturn_eq]
  split
  · rename_i h
    have ha := (u.cache_eq (fun i => ((buildTree m L B (t i)).get (h i)).cachedPrepare L B)).trans
      (funext fun i => CompiledTree.cachedPrepare_eq _ _ _)
    rw [Option.map_map]
    erw [ha]
    rfl
  · rfl

def LevelCode.attachWith (key : WireOrder K) (c : LevelCode t q) (h : c.Linked)
    (p : ForestImage c.next.task q) : ForestImage t q :=
  let down : Pass (FamilyIn t) c.next.inputs c.memory.index.carrier := h.1 ▸ c.prepare.2
  let up : List (List (CNOT (AdditionWires c.next.outputs (FamilyOut t) (Fin (3*q))))) :=
    h.2 ▸ c.restore.2
  let v := Bank.indexed key fun i => (t i).outputs
  let mid := p.relabel c.next.src c.next.dst
  (StepImage.prepend c.memory down mid).extend v up


def indexedTerminal (t : K → Task) (o : VisitOrder K) (key : WireOrder K) (m q : ℕ) :
    ForestImage t q :=
  let a := Pass.parallel o (fun i => terminalPass (t i)) (2*m+1)
  ⟨Bank.indexed key (fun i => (t i).outputs.append Bank.empty),
    CNOT.embedLayers ⟨Sum.inl,Sum.inl_injective⟩ a.layers,a.output⟩

def compileIndexed (m L B k q : ℕ) : ℕ → {K : Type} → [Fintype K] → [DecidableEq K] →
    (t : K → Task) → (o : VisitOrder K) → VisitIndex o → Option (ForestImage t q)
  | 0, _, _, _, t, o, u => some (indexedTerminal t o u.labels m q)
  | r+1, _, _, _, t, o, u =>
    match h : indexedLevel m L B k q t o u u.labels with
    | none => none
    | some z =>
      (compileIndexed m L B k q r z.1.next.task z.1.next.order z.2).map
        (z.1.attachWith u.labels (compileLevel_linked (by
          rw [← indexedLevel_eq m L B k q t o u,h]; rfl)))

theorem compileIndexed_eq (m L B k q r : ℕ) (t : K → Task) (o : VisitOrder K) (u : VisitIndex o) :
    compileIndexed m L B k q r t o u = compileForest m L B k q r t o := by
  induction r generalizing K with
  | zero => rw [compileIndexed,compileForest,u.labels_eq]; rfl
  | succ r ih =>
    rw [compileIndexed,compileForest]
    have he := indexedLevel_eq m L B k q t o u
    split
    · rename_i h
      rw [h] at he
      simp only [Option.map_none] at he
      split <;> first | rfl | grind
    · rename_i z h
      rw [h] at he
      simp only [Option.map_some] at he
      split
      · grind
      rename_i c hc
      obtain rfl : z.1 = c := Option.some.inj (he.trans hc)
      simp only [ih,u.labels_eq]
      rfl

namespace EvalTree
def familyIndexed {K : Type} [Fintype K] [DecidableEq K] (o : VisitOrder K) (u : VisitIndex o) (t : K → Task)
    (m L B k q : ℕ) : Option (FamilyLayers t) :=
  (compileIndexed m L B k q L t o u).map fun c =>
    let pool : Bank := ⟨⟨Fin (3*q)⟩,WireOrder.numbered (Equiv.refl _)⟩
    ⟨c.memory.append pool,(Shared.readout c.layers c.output).publish (outputOrder o t)⟩


variable {P U : Type} [DecidableEq P] [DecidableEq U] [Fintype P] [Fintype U]

def slicedIndexed (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (m L B k q : ℕ) : Option (AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U))) :=
  let t := fun _ : Finset P => (⟨⟨U⟩,k,vo⟩ : Task)
  (familyIndexed (WireOrder.masks po).toVisitOrder (VisitIndex.masks po) t m L B k q).map fun c =>
    ⟨sliceBank po vo k c.1,joinSliceLayers k po vo c.2⟩

theorem slicedIndexed_eq (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (m L B k q : ℕ) : slicedIndexed po vo m L B k q = slicedLayers po vo m L B k q := by
  simp only [slicedIndexed,slicedLayers,familyIndexed,familyLayers,compileIndexed_eq]

end EvalTree
end QLDPCEncoding.AdditiveFFT
