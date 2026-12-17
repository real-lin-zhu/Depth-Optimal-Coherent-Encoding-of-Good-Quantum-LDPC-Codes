import QLDPCEncoding.RowLinkListing

namespace QLDPCEncoding.TailEvaluation
open Finset

variable {q : ℕ}

def masks (q : ℕ) : List (Finset (Fin q)) :=
  (List.finRange (2^q)).map (RowMap.slot (Equiv.refl _) (le_refl _))

def selectMasks (P : Finset (Fin q) → Prop) [DecidablePred P] :
    List {s // P s} :=
  (masks q).filterMap fun s => if h : P s then some ⟨s,h⟩ else none

theorem selected (P : Finset (Fin q) → Prop) [DecidablePred P] :
    (selectMasks P).Nodup ∧ ∀ s, s ∈ selectMasks P := by
  let a : Fin (2^q) ↪ Finset (Fin q) := RowMap.slot (Equiv.refl _) (le_refl _)
  have ha := (Fintype.bijective_iff_injective_and_card a).mpr ⟨a.injective,by simp⟩
  constructor
  · apply List.Nodup.filterMap _ ((List.nodup_finRange _).map a.injective)
    intro x y b hx hy
    split at hx
    · split at hy
      · cases hx
        cases hy
        rfl
      · cases hy
    · cases hx
  · rintro ⟨s,hs⟩
    obtain ⟨i,hi⟩ := ha.2 s
    exact List.mem_filterMap.mpr ⟨s,List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩,by simp [hs]⟩

theorem copyOrder {I : Type} [Fintype I] [DecidableEq I] (xs : List I)
    (hn : xs.Nodup) (ha : ∀ i, i ∈ xs) :
    (xs.map fun i => (i,i)).Perm (BorrowedReadout.copy I).edges.toList := by
  apply (List.perm_ext_iff_of_nodup (hn.map (fun _ _ h => congrArg Prod.fst h))
    (nodup_toList _)).mpr
  intro p
  simp [BorrowedReadout.copy,Matching.ofEquiv,ha]

def numberedStage (i : Fin q) :=
  ((selectMasks (fun s => i ∉ s)).map fun s => (s,s)).map (position i).gate

theorem numberedStage_spec (i : Fin q) :
    (numberedStage i).Pairwise CNOT.Disjoint ∧
    (numberedStage i).length ≤ 2^q ∧
    ∀ x, CNOT.run (numberedStage i) x = CNOT.run (stage i) x := by
  obtain ⟨hn,ha⟩ := selected (fun s => i ∉ s)
  obtain ⟨hv,hl,hr⟩ := (position i).permuted_matching (BorrowedReadout.copy _)
    (copyOrder _ hn ha)
  exact ⟨hv,hl.le.trans (by simp [BorrowedReadout.copy]),hr⟩

def numberedTransform (q : ℕ) := (List.finRange q).reverse.map numberedStage

theorem numberedTransform_spec (q : ℕ) :
    CNOT.ValidLayers (numberedTransform q) ∧
    (numberedTransform q).length = q ∧
    (numberedTransform q).flatten.length ≤ q*2^q ∧
    ∀ v, CNOT.run (numberedTransform q).flatten v = CNOT.run (full (Fin q)).flatten v := by
  refine ⟨?_,by simp [numberedTransform],?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact (numberedStage_spec i).1
  · have h (l : List (Fin q)) : (l.map numberedStage).flatten.length ≤ l.length*2^q := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add ih (numberedStage_spec i).2.1
    simpa [numberedTransform] using h (List.finRange q).reverse
  · have h (l : List (Fin q)) (v : Bits (Finset (Fin q))) :
        CNOT.run (l.map numberedStage).flatten v = CNOT.run (l.map stage).flatten v := by
      induction l generalizing v with
      | nil => rfl
      | cons i l ih =>
        simp only [List.map_cons,List.flatten_cons,CNOT.run_append,(numberedStage_spec i).2.2,ih]
    intro v
    rw [numberedTransform,h]
    change CNOT.run (layers (List.finRange q)).flatten v = _
    funext s
    rw [partialRun _ (List.nodup_finRange _),full,layers]
    have hu : (List.finRange q).toFinset = univ := by ext; simp
    rw [hu]
    exact (by simpa only [toList_toFinset,layers] using
      (partialRun (univ : Finset (Fin q)).toList (nodup_toList _) v s).symm)

end QLDPCEncoding.TailEvaluation
