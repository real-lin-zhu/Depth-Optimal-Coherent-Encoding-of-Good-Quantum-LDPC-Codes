import QLDPCEncoding.RestrictedZeta

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT Finset

variable {I : Type} [DecidableEq I] {E : Finset (Finset I)}
  (h : ClosedBelow E) (v : VisitOrder I) (o : VisitOrder E)

def topRows (i : I) : List (Top E i) :=
  o.items.filterMap fun s => if hs : i ∈ s.val then some ⟨s,hs⟩ else none

theorem topRows_spec (i : I) :
    (topRows o i).Nodup ∧ ∀ x, x ∈ topRows o i := by
  constructor
  · apply List.Nodup.filterMap _ o.unique
    intro x y b hx hy
    split at hx <;> split at hy <;> cases hx <;> cases hy
    rfl
  · rintro ⟨s,hs⟩
    exact List.mem_filterMap.mpr ⟨s,o.all s,by simp [hs]⟩

def orderedStage (i : I) :=
  localCopy (pairAt E h i) (topRows o i)

theorem orderedStage_spec (i : I) :
    (orderedStage h o i).Pairwise CNOT.Disjoint ∧
    (orderedStage h o i).length ≤ E.card ∧
    ∀ x, CNOT.run (orderedStage h o i) x = CNOT.run (restrictedStage E h i) x := by
  obtain ⟨a,b,c⟩ := localCopy_spec (pairAt E h i) _ (topRows_spec o i)
  exact ⟨a,b.le.trans ((Fintype.card_le_of_injective (fun p : Top E i => p.val)
    Subtype.val_injective).trans_eq (Fintype.card_coe _)),c⟩

def orderedZeta : TableProgram E where
  layers := v.items.reverse.map (orderedStage h o)
  valid := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact (orderedStage_spec h o i).1

variable [Fintype I]

theorem orderedZeta_spec :
    (orderedZeta h v o).depth = Fintype.card I ∧
    (orderedZeta h v o).gates ≤ Fintype.card I * E.card ∧
    CNOT.linearRun (orderedZeta h v o).layers.flatten = zeta E h := by
  have hd : v.items.length = Fintype.card I := (WireOrder.labels v).length
  refine ⟨by simp [orderedZeta,TableProgram.depth,hd],?_,?_⟩
  · have aux (l : List I) :
        (l.map (orderedStage h o)).flatten.length ≤ l.length * E.card := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add ih (orderedStage_spec h o i).2.1
    simpa [TableProgram.gates,orderedZeta,hd] using aux v.items.reverse
  · have aux (l : List I) (u : Bits E) (y : Bits (Finset I)) (hy : ∀ s : E, u s = y s.val)
        (s : E) : CNOT.run (l.map (orderedStage h o)).flatten u s =
          CNOT.run (l.map stage).flatten y s.val := by
      induction l generalizing u y with
      | nil => exact hy s
      | cons i l ih =>
        simp only [List.map_cons,List.flatten_cons,CNOT.run_append,(orderedStage_spec h o i).2.2]
        exact ih _ _ (restrictedStageRun E h i u y hy)
    apply LinearMap.ext
    intro x
    funext s
    have hx : ∀ t : E, x t = pad E x t.val := fun t => by simp [pad,t.property]
    have hu : v.items.toFinset = univ :=
      eq_univ_of_forall fun i => List.mem_toFinset.mpr (v.all i)
    rw [CNOT.linearRun_apply,zetaRun E h x _ hx]
    rw [← fullRun]
    refine (aux v.items.reverse x _ hx s).trans ?_
    change CNOT.run (layers v.items).flatten _ _ = _
    rw [partialRun _ v.unique,hu,full,partialRun _ (nodup_toList _),toList_toFinset]

def zetaRows :=
  CNOT.embedLayers (CleanAddition.outputOnly (I := ↥E) (W := Empty))
    (CNOT.reverseLayers (orderedZeta h v o).layers) ++ copyRows o ++
    CNOT.embedLayers CleanAddition.outputOnly (orderedZeta h v o).layers

theorem zetaRows_spec :
    ∃ A : CleanAddition (zeta E h) Empty,
      A.layers.length = 1+2*Fintype.card I ∧
      A.layers.flatten.length ≤ E.card+2*(Fintype.card I*E.card) ∧
      A.layers = zetaRows h v o := by
  obtain ⟨C,d,g,hc⟩ := copyLeaf o
  obtain ⟨A,da,ga,ha⟩ := C.postTransform (orderedZeta h v o)
  obtain ⟨hd,hg,he⟩ := orderedZeta_spec h v o
  rw [← he]
  refine ⟨A,?_,?_,?_⟩
  · rw [da,d,hd]
  · rw [ga,g,Fintype.card_coe]
    omega
  · rw [ha,hc]; rfl

end QLDPCEncoding.TailEvaluation
