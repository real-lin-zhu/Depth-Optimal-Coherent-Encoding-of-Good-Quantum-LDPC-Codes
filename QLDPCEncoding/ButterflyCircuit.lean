import QLDPCEncoding.AddresswiseAddition
import QLDPCEncoding.BorrowedReadout

namespace QLDPCEncoding.ButterflyCircuit
noncomputable section
open Finset
variable {I B : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] (M : B → Matrix I I Bit)

def diagonal (k : I) : Matching (B × I) (B × I) where
  edges := (univ.filter fun p : B × I => M p.1 p.2 (p.2+k) ≠ 0).map
    ⟨fun p => (p,(p.1,p.2+k)),fun _ _ h => congrArg Prod.fst h⟩
  targets := by
    intro a ha b hb h
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := mem_map.mp hb
    change x = y at h
    rw [h]
  controls := by
    intro a ha b hb h
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := mem_map.mp hb
    change (x.1,x.2+k) = (y.1,y.2+k) at h
    have : x = y := Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2)
    rw [this]

theorem diagonalRun (k : I) (x : Bits (B × I)) (b : B) (i : I) :
    (diagonal M k).linear x (b,i) = M b i (i+k) * x (b,i+k) := by
  rw [Matching.linear_apply,diagonal,sum_map,sum_filter,sum_eq_single (b,i)]
  · by_cases h : M b i (i+k) = 0
    · simp [h]
    · have h1 : M b i (i+k) = 1 := by
        have hb : ∀ a : Bit, a ≠ 0 → a = 1 := by decide
        exact hb _ h
      simp [h1]; exact if_pos rfl
  · intro p _ h; simp; intro _ e; exact (h e).elim
  · simp

def sweep : SparseLayers (B × I) (B × I) := (univ : Finset I).toList.map (diagonal M)

theorem sweepRun (x : Bits (B × I)) (b : B) (i : I) :
    (sweep M).linear x (b,i) = (M b).mulVec (fun j => x (b,j)) i := by
  have he (l : List I) :
      SparseLayers.linear (l.map (diagonal M)) x (b,i) =
        (l.map fun k => M b i (i+k) * x (b,i+k)).sum := by
    induction l with
    | nil => simp [SparseLayers.linear]
    | cons k l ih => simp only [List.map_cons,SparseLayers.linear,LinearMap.add_apply,Pi.add_apply,diagonalRun,ih,List.sum_cons]
  rw [sweep,he,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => M b i j * x (b,j))

omit [DecidableEq B] [DecidableEq I] in
theorem sweepCost : (sweep M).length = Fintype.card I ∧
    SparseLayers.gateCount (sweep M) ≤ Fintype.card I * (Fintype.card B * Fintype.card I) := by
  refine ⟨by simp [sweep],?_⟩
  have h (l : List I) : SparseLayers.gateCount (l.map (diagonal M)) ≤
      l.length * (Fintype.card B * Fintype.card I) := by
    induction l with
    | nil => simp [SparseLayers.gateCount]
    | cons k l ih =>
      rw [List.length_cons,Nat.succ_mul,add_comm]
      apply Nat.add_le_add _ ih
      simp only [diagonal,card_map]
      exact (card_filter_le _ _).trans (by simp)
  simpa [sweep] using h (univ : Finset I).toList

abbrev Wire (B I : Type) := B × Bool × I

def address (t : Bool) : (B × I) ↪ Wire B I :=
  ⟨fun p => (p.1,t,p.2),by rintro ⟨a,i⟩ ⟨b,j⟩ h; simpa using h⟩

def first : GatePlacement (B × I) (B × I) (Wire B I) :=
  ⟨address true,address false,by intro x y h; cases congrArg (fun p : Wire B I => p.2.1) h⟩

def second : GatePlacement (B × I) (B × I) (Wire B I) :=
  ⟨address false,address true,by intro x y h; cases congrArg (fun p : Wire B I => p.2.1) h⟩

def circuit : List (List (CNOT (Wire B I))) :=
  first.emitLayers (sweep M) ++ [second.emit (BorrowedReadout.copy (B × I))]

theorem run (x : Bits (Wire B I)) (b : B) (t : Bool) (i : I) :
    CNOT.run (circuit M).flatten x (b,t,i) =
      let u := x (b,false,i) + (M b).mulVec (fun j => x (b,true,j)) i
      if t then x (b,true,i) + u else u := by
  let y := CNOT.run (first.emitLayers (sweep M)).flatten x
  have h₁ : y (b,false,i) = x (b,false,i) + (M b).mulVec (fun j => x (b,true,j)) i := by
    have h := first.run_emitLayers_target (sweep M) x (b,i)
    rw [sweepRun] at h
    exact h
  have h₂ : y (b,true,i) = x (b,true,i) :=
    first.run_emitLayers_off _ _ _ (by intro q h; cases congrArg (fun p : Wire B I => p.2.1) h)
  rw [circuit,List.flatten_append,List.flatten_singleton,CNOT.run_append]
  cases t
  · exact (second.run_emit_off_target _ y _ (by intro q h; cases congrArg (fun p : Wire B I => p.2.1) h)).trans h₁
  · have h := second.run_emit_target (BorrowedReadout.copy (B × I)) y (b,i)
    rw [BorrowedReadout.copy,Matching.linear_ofEquiv] at h
    exact h.trans (congrArg₂ (· + ·) h₂ h₁)

theorem resources : CNOT.ValidLayers (circuit M) ∧ (circuit M).length = Fintype.card I + 1 ∧
    (circuit M).flatten.length ≤ (Fintype.card I + 1) * (Fintype.card B * Fintype.card I) := by
  obtain ⟨hd,hg⟩ := sweepCost M
  refine ⟨?_,by simp [circuit,hd],?_⟩
  · intro l hl
    simp only [circuit,List.mem_append,List.mem_singleton] at hl
    rcases hl with h|rfl
    · exact first.emitLayers_valid _ _ h
    · exact List.Pairwise.imp_of_mem (fun ha hb hne =>
        GatePlacement.emitted_gates_disjoint _ _ ha hb hne) (GatePlacement.emit_nodup _ _)
  · rw [circuit,List.flatten_append,List.flatten_singleton,List.length_append,
      GatePlacement.emitLayers_size,GatePlacement.length_emit,Nat.succ_mul]
    exact Nat.add_le_add hg (by simp [BorrowedReadout.copy])

end
end QLDPCEncoding.ButterflyCircuit
