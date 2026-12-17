import QLDPCEncoding.RankStages

namespace QLDPCEncoding.TailEvaluation
noncomputable section
open Finset Polynomial

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) (h : ClosedBelow E)

abbrev Rank (I : Type) [Fintype I] := Fin (Fintype.card I+1)
def rank (s : Finset I) : Rank I := ⟨s.card,Nat.lt_succ_of_le (card_le_univ _)⟩

def slot (J : Type) : J × E ↪ (J × Rank I) × E where
  toFun p := ((p.1,rank p.2.val),p.2)
  inj' := by rintro ⟨j,s⟩ ⟨k,t⟩ he; simp at he; simp [he]

def load (x : Bits (J × E)) (i : J) := pad E (fun t => x (i,t))
def bank (x : Bits (J × E)) :=
  CleanAddition.fiberMap (J × Rank I) (zeta E h) (CleanAddition.padTarget (slot E J) x)

omit [Fintype J] [DecidableEq J] in
theorem bankAt (x : Bits (J × E)) (i : J) (r : Rank I) (s : E) :
    bank E h x ((i,r),s) =
      ∑ t ∈ s.val.powerset, if rank t = r then load E x i t else 0 := by
  apply zetaRun
  intro t
  by_cases he : rank t.val = r
  · subst r
    rw [if_pos rfl,load,pad,dif_pos t.property]
    exact CleanAddition.padTargetAt (slot E J) x (i,t)
  · rw [if_neg he]
    apply CleanAddition.padTargetOff
    rintro ⟨⟨j,u⟩,hu⟩
    change ((j,rank u.val),u) = ((i,r),t) at hu
    simp only [Prod.mk.injEq] at hu
    exact he (hu.2 ▸ hu.1.2)

def decode (x : Bits (J × Rank I)) (i : J) : Polynomial Bit :=
  ∑ r : Rank I, monomial r.val (x (i,r))

omit [Fintype J] [DecidableEq J] in
theorem decodeBank (x : Bits (J × E)) (i : J) (s : E) :
    decode (fun p => bank E h x (p,s)) i = ranked (load E x i) s.val := by
  unfold decode
  simp_rw [bankAt,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (rank t)]
  · rw [if_pos rfl]; rfl
  · intro r _ hr; rw [if_neg (Ne.symm hr),map_zero]
  · simp

variable (M : J → J → Bits (Finset I))

def mix (s : E) : Bits (J × Rank I) →ₗ[Bit] Bits (J × Rank I) where
  toFun x p := ∑ i, (decode x i * ranked (M p.1 i) s.val).coeff p.2.val
  map_add' x y := by
    have he (i : J) : decode (x+y) i = decode x i + decode y i := by
      simp [decode,sum_add_distrib]
    funext p
    simp only [he,add_mul,coeff_add,sum_add_distrib,Pi.add_apply]
  map_smul' a x := by
    have he (i : J) : decode (a • x) i = a • decode x i := by
      simp only [decode,Pi.smul_apply,smul_sum,map_smul]
    funext p
    simp only [he,smul_mul_assoc,coeff_smul,Pi.smul_apply,RingHom.id_apply,smul_sum]

def convolution := sandwich E h (mix E M) (slot E J)

theorem convolutionAt (x : Bits (J × E)) (j : J) (s : E) :
    convolution E h M x (j,s) = ∑ i, ∑ t ∈ s.val.powerset, load E x i t * M j i (s.val \ t) := by
  let f := fun u => ∑ i, (ranked (load E x i) u * ranked (M j i) u).coeff s.val.card
  have hv : convolution E h M x (j,s) = ∑ u ∈ s.val.powerset, f u := by
    change zeta E h (fun u => mix E M u (fun p => bank E h x (p,u)) (j,rank s.val)) s = _
    apply zetaRun
    intro u
    change (∑ i, (decode (fun p => bank E h x (p,u)) i * ranked (M j i) u.val).coeff
      s.val.card) = _
    simp_rw [decodeBank]
    rfl
  rw [hv]
  unfold f
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← finsetSum_coeff,rankedProduct]

theorem convolutionMatrix (x : Bits (J × E)) (j : J) (s : E) :
    convolution E h M x (j,s) = ∑ i, ∑ t : E,
      (if t.val ⊆ s.val then M j i (s.val \ t.val) else 0) * x (i,t) := by
  rw [convolutionAt]
  apply sum_congr rfl
  intro i _
  rw [← sum_attach]
  refine sum_bij_ne_zero (fun t _ _ => ⟨t.val,h _ s.property _ (mem_powerset.mp t.property)⟩)
    ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro a _ _ b _ _ hab
    exact Subtype.ext (congrArg (fun z : E => z.val) hab)
  · intro t _ hn
    have ht : t.val ⊆ s.val := by
      by_contra hh
      rw [if_neg hh,zero_mul] at hn
      contradiction
    refine ⟨⟨t.val,mem_powerset.mpr ht⟩,by simp,?_,rfl⟩
    rw [if_pos ht] at hn
    simpa [load,pad,t.property,mul_comm] using hn
  · intro t _ _
    have ht := mem_powerset.mp t.property
    simp [load,pad,h _ s.property _ ht,ht,mul_comm]

end
end QLDPCEncoding.TailEvaluation
