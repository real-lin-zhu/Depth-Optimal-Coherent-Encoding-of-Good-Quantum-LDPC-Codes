import QLDPCEncoding.TreeBatch

namespace QLDPCEncoding.TableStep
noncomputable section
open Finset
variable {K S : Type} [DecidableEq K] [DecidableEq S] {X Y : K → Type}
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

abbrev Memory (X Y : K → Type) := (Σ i, X i) ⊕ (Σ i, Y i)

def includeRows (l : List K) :
    Memory (fun i : l.toFinset => X i) (fun i : l.toFinset => Y i) ↪ Memory X Y where
  toFun := Sum.elim (fun x => .inl ⟨x.1.val,x.2⟩) (fun y => .inr ⟨y.1.val,y.2⟩)
  inj' := by
    rintro (⟨⟨i,hi⟩,x⟩|⟨⟨i,hi⟩,x⟩) (⟨⟨j,hj⟩,y⟩|⟨⟨j,hj⟩,y⟩) h
    · obtain ⟨rfl,hxy⟩ := Sigma.mk.inj (Sum.inl.inj h)
      rw [show x = y from eq_of_heq hxy]
    · cases h
    · cases h
    · obtain ⟨rfl,hxy⟩ := Sigma.mk.inj (Sum.inr.inj h)
      rw [show x = y from eq_of_heq hxy]

variable (T : ∀ i, Bits (X i) →ₗ[Bit] Bits (Y i))

def updates (l : List K) (p : TableStep (Memory X Y) S) : Prop :=
  (∀ v i, p.effect v (.inl i) = v (.inl i)) ∧
  ∀ v i y, p.effect v (.inr ⟨i,y⟩) =
    if i ∈ l then v (.inr ⟨i,y⟩) + T i (fun x => v (.inl ⟨i,x⟩)) y else v (.inr ⟨i,y⟩)

theorem updatesOfWrite (l : List K) (p : TableStep (Memory X Y) S)
    (h : p.effect = write (includeRows l)
      (CleanAddition.blockMap (fun i : l.toFinset => T i))) : updates T l p := by
  constructor
  · intro v i
    rw [h]
    exact writeOff _ _ _ _ (by intro j hj; cases hj)
  intro v i y
  rw [h]
  split
  · rename_i hi
    exact writeAt (includeRows l) (CleanAddition.blockMap (fun i : l.toFinset => T i))
      v ⟨⟨i,List.mem_toFinset.mpr hi⟩,y⟩
  · rename_i hi
    apply writeOff
    rintro ⟨⟨j,hj⟩,z⟩ he
    obtain ⟨rfl,_⟩ := Sigma.mk.inj (Sum.inr.inj he)
    exact hi (List.mem_toFinset.mp hj)

def follow {M : Type} [DecidableEq M] (p r : TableStep M S) : TableStep M S where
  program := p.program.seq r.program
  effect v := r.effect (p.effect v)
  restore v := by rw [TableProgram.seqRun,p.restore,r.restore]

theorem updatesAppend {l r : List K} (h : (l++r).Nodup)
    {p s : TableStep (Memory X Y) S} (hp : updates T l p) (hs : updates T r s) :
    updates T (l++r) (p.follow s) := by
  constructor
  · intro v i
    exact (hs.1 _ _).trans (hp.1 _ _)
  intro v i y
  change s.effect (p.effect v) _ = _
  rw [hs.2,hp.2]
  simp only [hp.1,List.mem_append]
  by_cases hl : i ∈ l
  · have hr : i ∉ r := fun hr => (List.nodup_append.mp h).2.2 i hl i hr rfl
    simp [hl,hr]
  · simp [hl]


inductive Trace (cert : List K → TableStep (Memory X Y) S → Prop) :
    List (List K) → List (List (CNOT (Memory X Y ⊕ S))) → Prop
  | nil : Trace cert [] []
  | cons {l ls p layers} : cert l p → Trace cert ls layers →
      Trace cert (l::ls) (p.program.layers ++ layers)

theorem collect (cert : List K → TableStep (Memory X Y) S → Prop) (g : K → ℕ) (d : ℕ) (ls : List (List K)) (h : ls.flatten.Nodup)
    (build : ∀ l ∈ ls, l.Nodup → ∃ p : TableStep (Memory X Y) S,
      updates T l p ∧ p.program.gates = (l.map g).sum ∧ p.program.depth = d ∧ cert l p) :
    ∃ p : TableStep (Memory X Y) S, updates T ls.flatten p ∧
      p.program.gates = (ls.flatten.map g).sum ∧ p.program.depth = ls.length*d ∧ Trace cert ls p.program.layers := by
  induction ls with
  | nil =>
    refine ⟨⟨⟨[],by simp [CNOT.ValidLayers]⟩,id,fun _ => rfl⟩,?_,rfl,?_,.nil⟩
    · simp [updates]
    · change 0 = 0*d; simp
  | cons l ls ih =>
    rw [List.flatten_cons] at h
    obtain ⟨hl,hs,_⟩ := List.nodup_append.mp h
    obtain ⟨p,hp,gp,dp,cp⟩ := build l (by simp) hl
    obtain ⟨s,hu,gs,ds,cs⟩ := ih hs (fun b hb => build b (by simp [hb]))
    refine ⟨p.follow s,updatesAppend T h hp hu,?_,?_,.cons cp cs⟩
    · simp [follow,gp,gs]
    · simp [follow,dp,ds,Nat.succ_mul,add_comm]

theorem publish [Fintype K] (p : TableStep (Memory X Y) S)
    (l : List K) (all : ∀ i, i ∈ l) (h : updates T l p) :
    ∃ A : CleanAddition (CleanAddition.blockMap T) S,
      A.layers.flatten.length = p.program.gates ∧ A.layers.length = p.program.depth ∧
      A.layers = CNOT.embedLayers (Equiv.sumAssoc (Σ i, X i) (Σ i, Y i) S).toEmbedding
        p.program.layers := by
  let e := (Equiv.sumAssoc (Σ i, X i) (Σ i, Y i) S).toEmbedding
  let Q := p.program.place e
  refine ⟨⟨Q.layers,Q.valid,?_⟩,TableProgram.placeGates _ _,TableProgram.placeDepth _ _,rfl⟩
  intro x y
  let v := additionWord x y (0 : Bits S)
  have hv : v ∘ e = Sum.elim (Sum.elim x y) (0 : Bits S) := by
    funext a; rcases a with (i|j)|s <;> rfl
  have he := TableProgram.placeRun e p.program v
  rw [hv,p.restore] at he
  funext a
  rcases a with i|⟨j,z⟩|s
  · exact (congrFun he (.inl (.inl i))).trans (h.1 _ _)
  · have hj := h.2 (Sum.elim x y) j z
    rw [if_pos (all j)] at hj
    exact (congrFun he (.inl (.inr ⟨j,z⟩))).trans hj
  · exact congrFun he (.inr s)

end
end QLDPCEncoding.TableStep
