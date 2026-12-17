import QLDPCEncoding.LeafTrace
import QLDPCEncoding.TreeBoundary
import QLDPCEncoding.SharedInput

namespace QLDPCEncoding.AdditiveFFT
open Finset

abbrev NamedSite := ℕ × LocalName
abbrev NamedGate := NamedSite × NamedSite

def attachSite (i : ℕ) (g : LocalGate) : NamedGate := ((i,g.1),(i,g.2))

def stageAt {X : Type} (ls : List (List X)) (n : ℕ) :=
  if h : n < ls.length then ls[n] else []

theorem stageAt_map {X Y : Type} (f : X → Y) (ls : List (List X)) (n : ℕ) :
    stageAt (ls.map (List.map f)) n = (stageAt ls n).map f := by
  by_cases h : n < ls.length <;> simp [stageAt,h]

def terminalSchedule (m : ℕ) (xs : List (ℕ × TaskCode)) :=
  let tables := xs.map fun x => (x.1,leafTrace x.2)
  (List.range (2*m+1)).map fun n =>
    tables.flatMap fun p => (stageAt p.2 n).map (attachSite p.1)

noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (t : K → Task)

abbrev FinalTables := Σ i, TerminalSpace (t i)

def locateTerminal (key : K → ℕ) (p : FamilyIn t ⊕ FinalTables t) : NamedSite :=
  let u := (Forward.layout (X := fun i => (t i).In) (U := fun i => TerminalSpace (t i))).symm p
  (key u.1,terminalName (t u.1) u.2)

omit [Fintype K] [DecidableEq K] in
theorem locateTerminal_inj {key : K → ℕ} (h : Function.Injective key) :
    Function.Injective (locateTerminal t key) := by
  let e := Forward.layout (X := fun i => (t i).In) (U := fun i => TerminalSpace (t i))
  intro x y
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective y
  unfold locateTerminal
  rw [e.symm_apply_apply,e.symm_apply_apply]
  dsimp only
  intro he
  obtain rfl := h (congrArg Prod.fst he)
  rw [terminalName_injective (t i) (congrArg Prod.snd he)]

def terminalPass (t : Task) : Pass t.In t.Out (TerminalSpace t) :=
  let e := ((Equiv.refl (Active (Fin t.dim) t.cap)).sumCongr
    (Equiv.sumEmpty (Finset (Fin t.dim)) Empty).symm).toEmbedding
  Pass.start (CNOT.embedLayers (leafRename t.cap t.order)
    (CNOT.embedLayers e (leafLayers t.dim t.cap)))

theorem terminalParallel (o : VisitOrder K) (m : ℕ) (ht : ∀ i, (t i).dim ≤ m) :
    ∃ R : Forward (familyValue t) (FinalTables t),
      R.prog.depth = 2*m+1 ∧ R.prog.gates ≤ (2*m+1)*∑ i, (t i).volume ∧
      R.image = Pass.parallel o (fun i => terminalPass (t i)) (2*m+1) ∧
      ∀ key : K → ℕ, R.prog.layers.map (List.map (gateEnds (locateTerminal t key))) =
        terminalSchedule m (o.items.map (fun i => (key i,taskCode (t i) false))) := by
  choose A hd hg hl he using fun i => terminalCircuit (t i)
  let P := fun i => Forward.start (A i)
  obtain ⟨R,dr,gr,lr,hr⟩ := Forward.parallel o P (2*m+1) (by
    intro i
    change (A i).layers.length ≤ _
    rw [hd]
    have := ht i
    omega)
  refine ⟨R,dr,?_,?_,?_⟩
  · rw [gr,mul_sum]
    exact sum_le_sum fun i _ => (hg i).trans (Nat.mul_le_mul_right _ (by have := ht i; omega))
  · have eq (i : K) : terminalPass (t i) = (P i).image := by
      change _ = Pass.start (A i).layers
      rw [hl]
      rfl
    rw [funext eq]
    unfold Forward.image
    rw [lr]
    congr 1
    exact Function.Embedding.ext hr
  intro key
  rw [lr,terminalSchedule]
  simp only [CNOT.embedLayers,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro n _
  rw [TableProgram.merge,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp only [Function.comp_apply,← he,stageAt_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro g _
  let e := Forward.layout (X := fun i => (t i).In) (U := fun i => TerminalSpace (t i))
  have hu (a : (t i).In ⊕ TerminalSpace (t i)) :
      locateTerminal t key (e ⟨i,a⟩) = (key i,terminalName (t i) a) := by
    unfold locateTerminal
    rw [e.symm_apply_apply]
  exact Prod.ext (hu g.control) (hu g.target)

end
end QLDPCEncoding.AdditiveFFT
