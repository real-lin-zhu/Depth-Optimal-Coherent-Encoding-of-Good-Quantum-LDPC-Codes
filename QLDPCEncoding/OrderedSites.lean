import QLDPCEncoding.NumberedTransform

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation BorrowedReadout

variable {n : ℕ} {X W : Type}

def sites (e : Fin n ≃ X) := (List.finRange n).map e

theorem sites_spec (e : Fin n ≃ X) :
    (sites e).Nodup ∧ ∀ x, x ∈ sites e :=
  ⟨(List.nodup_finRange _).map e.injective,fun x =>
    List.mem_map.mpr ⟨e.symm x,List.mem_finRange _,e.apply_symm_apply x⟩⟩

def subsets (e : Fin n ≃ X) := (masks n).map e.finsetCongr

theorem subsets_spec (e : Fin n ≃ X) :
    (subsets e).Nodup ∧ (∀ x, x ∈ subsets e) ∧ (subsets e).length = 2^n := by
  let a : Fin (2^n) ↪ Finset (Fin n) := RowMap.slot (Equiv.refl _) (le_refl _)
  have ha := (Fintype.bijective_iff_injective_and_card a).mpr ⟨a.injective,by simp⟩
  refine ⟨((List.nodup_finRange _).map a.injective).map e.finsetCongr.injective,
    fun x => ?_,by simp [subsets,masks]⟩
  obtain ⟨i,hi⟩ := ha.2 (e.finsetCongr.symm x)
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩,
    e.finsetCongr.apply_symm_apply _⟩

def localCopy (p : GatePlacement X X W) (xs : List X) :=
  (xs.map fun i => (i,i)).map p.gate

theorem localCopy_spec [Fintype X] [DecidableEq X] [DecidableEq W]
    (p : GatePlacement X X W) (xs : List X) (h : xs.Nodup ∧ ∀ x, x ∈ xs) :
    (localCopy p xs).Pairwise CNOT.Disjoint ∧
    (localCopy p xs).length = Fintype.card X ∧
    ∀ x, CNOT.run (localCopy p xs) x = CNOT.run (p.emit (copy X)) x := by
  simpa only [localCopy,copy,Matching.card_ofEquiv] using
    p.permuted_matching (copy X) (copyOrder xs h.1 h.2)

end QLDPCEncoding.AdditiveFFT
