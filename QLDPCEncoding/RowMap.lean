import QLDPCEncoding.BooleanCircuit

/-! Binary maps for the small row groups of Appendix E. The Boolean
transform of a vector supported at the empty set replicates one bit.
Its transpose sums the copies. Only nonzero matrix entries connect
the two rectangles, each by a single gate in the same layer. -/

namespace QLDPCEncoding.RowMap
noncomputable section
open Finset QEC.Coding

variable (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def fan : Bits I →ₗ[Bit] Bits (I × Finset J) :=
  LinearMap.funLeft Bit Bit Prod.fst

omit [DecidableEq J] in
theorem parity (v : Bits (I × Finset J)) (i : I) :
    transpose (fan I J) v i = ∑ t, v (i,t) := by
  have h := wordPairing_wordLinearMapTranspose (fan I J) v (Pi.single i 1)
  calc
    _ = ∑ k : I, ∑ t : Finset J, if k = i then v (k,t) else 0 := by
      simp [wordPairing_apply, dotProduct, Fintype.sum_prod_type, fan,
        Pi.single_apply, mul_ite] at h
      exact h
    _ = _ := by
      rw [sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp

variable {I J} {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def links (a : I ↪ Finset P) (b : J ↪ Finset Q) (M : Matrix J I Bit) :
    Matching (I × Finset Q) (J × Finset P) where
  edges := (univ.filter fun p : J × I => M p.1 p.2 ≠ 0).map
    ⟨fun p => ((p.1,a p.2),(p.2,b p.1)), by
      intro p q h
      exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)⟩
  targets := by
    intro x hx y hy h
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    obtain ⟨q,_,rfl⟩ := mem_map.mp hy
    change (p.1,a p.2) = (q.1,a q.2) at h
    rw [show p = q from Prod.ext (Prod.mk.inj h).1 (a.injective (Prod.mk.inj h).2)]
  controls := by
    intro x hx y hy h
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    obtain ⟨q,_,rfl⟩ := mem_map.mp hy
    change (p.2,b p.1) = (q.2,b q.1) at h
    rw [show p = q from Prod.ext (b.injective (Prod.mk.inj h).2) (Prod.mk.inj h).1]

omit [DecidableEq I] [Fintype Q] [DecidableEq Q] in
theorem factor (a : I ↪ Finset P) (b : J ↪ Finset Q) (M : Matrix J I Bit) :
    ((transpose (fan J P)).comp (links a b M).linear).comp (fan I Q) = M.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext j
  rw [LinearMap.comp_apply,LinearMap.comp_apply,parity]
  simp only [Matching.linear_apply,links,sum_map,sum_filter]
  rw [sum_comm,Fintype.sum_prod_type,sum_eq_single j]
  · change (∑ i, ∑ t : Finset P, if M j i ≠ 0 then
        (if (j,a i) = (j,t) then x i else 0) else 0) = ∑ i, M j i * x i
    apply sum_congr rfl
    intro i _
    by_cases h : M j i = 0
    · simp [h]
    · have one : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
      simp [one _ h]
  · intro k _ hk
    change (∑ i, ∑ t : Finset P, if M k i ≠ 0 then
        (if (k,a i) = (j,t) then x i else 0) else 0) = 0
    simp [hk]
  · simp

abbrev Scratch (I J P Q : Type) :=
  (I × Finset Q) ⊕ ((I × Empty) ⊕
    ((J × Finset P) ⊕ (Empty ⊕ BorrowedReadout.Bank (J × Finset P) J (J × Empty))))

def copyCost (i q : ℕ) := i * (2 * (q * 2 ^ q) + 1)

instance scratchDec : DecidableEq (Scratch I J P Q) := by
  letI : DecidableEq (BorrowedReadout.Bank (J × Finset P) J (J × Empty)) := inferInstance
  letI : DecidableEq (Empty ⊕ BorrowedReadout.Bank (J × Finset P) J (J × Empty)) := inferInstance
  letI : DecidableEq ((J × Finset P) ⊕ (Empty ⊕ BorrowedReadout.Bank (J × Finset P) J (J × Empty))) := inferInstance
  unfold Scratch
  infer_instance

omit [DecidableEq I] [DecidableEq J] in
theorem scratch (p q : ℕ) :
    Fintype.card (Scratch I J (Fin p) (Fin q)) =
      Fintype.card I * 2 ^ q + (Fintype.card J * 2 ^ p +
        (Fintype.card J * 2 ^ p + Fintype.card J)) := by
  simp [Scratch,BorrowedReadout.Bank,AdditionWires]

end
end QLDPCEncoding.RowMap
