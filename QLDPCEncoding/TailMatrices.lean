import QLDPCEncoding.RankProduct

namespace QLDPCEncoding.TailProjection
noncomputable section
open Finset TailEvaluation QEC.Coding AdditiveFFT
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) (h : ClosedBelow E)

theorem swapped (M : J → J → Bits (Finset I)) (x : Bits (J × E)) (j : J) (s : E) :
    transpose (convolution E h M) x (j,s) =
      ∑ i, ∑ t : E, (if s.val ⊆ t.val then M i j (t.val \ s.val) else 0) * x (i,t) := by
  let T := convolution E h M
  have he := wordPairing_wordLinearMapTranspose (transpose T) (Pi.single (j,s) 1) x
  change wordPairing (transpose (transpose T) (Pi.single (j,s) 1)) x =
    wordPairing (Pi.single (j,s) 1) (transpose T x) at he
  rw [transpose_transpose] at he
  have hs (i : J) (t : E) : T (Pi.single (j,s) 1) (i,t) =
      (if s.val ⊆ t.val then M i j (t.val \ s.val) else 0) := by
    unfold T
    rw [convolutionMatrix,sum_eq_single j]
    · rw [sum_eq_single s]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · intro a _ ha; simp [ha]
    · simp
  have hx : transpose T x (j,s) = ∑ p, T (Pi.single (j,s) 1) p * x p := by
    simpa [wordPairing_apply,dotProduct,Pi.single_apply] using he.symm
  rw [hx,Fintype.sum_prod_type]
  simp_rw [hs]

variable {G : Type} [CommGroup G] [Fintype G] (gen : I → G) (e : Finset I ≃ G)
  (he : ∀ s, e s = ∏ i ∈ s, gen i) (hg : ∀ i, gen i ^ 2 = 1)
  (M : Matrix J J (MonoidAlgebra Bit G))

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
variable (ord : Fin (Fintype.card I) ≃ I) (o : VisitOrder E)
  (jo : Fin (Fintype.card J) ≃ J)

def inputs := fun i j => readTable ord (fun t => (M i j).coeff (e t))

omit [Fintype J] [DecidableEq J] in
theorem inputs_eq : inputs e M ord = fun i j => read e (M i j) := by
  funext i j s
  exact readTable_eq ord _ _

include he hg h in
theorem lowProduct (p : ℕ) (hp : channels J I ≤ 2^p) :
    ∃ A : CleanAddition (inner gen e E M) (RankWork E (J × Rank I) p),
      A.layers.length = 8*Fintype.card I+24*p+31 ∧
      A.layers.flatten.length ≤ rankGates (Fintype.card I) (Fintype.card J)
        (channels J I) p * E.card ∧
      Fintype.card (RankWork E (J × Rank I) p) = rankSpace (channels J I) p * E.card ∧
      A.layers = productRows E h ord o jo (inputs e M ord) hp := by
  let v := fun i j => read e (M i j)
  have hv : inner gen e E M = convolution E h v := by
    apply LinearMap.ext
    intro x
    funext y
    obtain ⟨j,s⟩ := y
    rw [entries gen e he hg,convolutionMatrix]
  rw [hv,inputs_eq]
  exact productRows_spec E h ord o jo v hp

include he hg in
theorem highProduct (hd : ClosedBelow (dual E)) (p : ℕ) (hp : channels J I ≤ 2^p) :
    ∃ A : CleanAddition (inner gen e E M) (HighWork E J p),
      A.layers.length = 4*(8*Fintype.card I+24*p+31)+4 ∧
      A.layers.flatten.length ≤ 4*(rankGates (Fintype.card I) (Fintype.card J)
        (channels J I) p * E.card) + 4*(Fintype.card J*E.card) ∧
      Fintype.card (HighWork E J p) = 2*(Fintype.card J*E.card) + rankSpace (channels J I) p * E.card ∧
      A.layers = highRows E ord o jo (inputs e M ord) hp hd := by
  let v := fun i j => read e (M j i)
  let u := (Equiv.refl J).prodCongr (flip E)
  let T := convolution (dual E) hd v
  have hv : inner gen e E M = (LinearEquiv.funCongrLeft Bit Bit u.symm).toLinearMap.comp
      ((transpose T).comp (LinearEquiv.funCongrLeft Bit Bit u).toLinearMap) := by
    apply LinearMap.ext
    intro x
    funext y
    obtain ⟨j,s⟩ := y
    change _ = transpose T (x ∘ u) (j,(flip E).symm s)
    rw [entries gen e he hg,swapped]
    apply sum_congr rfl
    intro i _
    refine Fintype.sum_equiv (flip E).symm _ _ ?_
    intro t
    change _ = (if s.valᶜ ⊆ t.valᶜ then read e (M j i) (t.valᶜ \ s.valᶜ) else 0) *
      x (i,flip E ((flip E).symm t))
    rw [Equiv.apply_symm_apply,highEntry]
  have hc : (dual E).card = E.card := by simpa using Fintype.card_congr (flip E)
  let b := pairOrder (dual E) (dualOrder E o) jo
  obtain ⟨A,d,g,w,ha⟩ := productRows_spec (dual E) hd ord (dualOrder E o) jo v hp
  obtain ⟨B,gb,db,hb⟩ := BorrowedReadout.orderedTranspose b b A
  obtain ⟨gr,dr⟩ := B.reindex_resources u u
  rw [hv]
  refine ⟨B.reindex u u,?_,?_,?_,?_⟩
  · rw [dr,db,d]
  · rw [gr,gb,Fintype.card_prod,Fintype.card_coe,hc]
    rw [hc] at g
    omega
  · rw [hc] at w
    unfold HighWork BorrowedReadout.Bank AdditionWires
    rw [Fintype.card_sum,Fintype.card_sum,w,Fintype.card_prod,Fintype.card_coe,hc]
    omega
  · rw [inputs_eq]
    simp only [CleanAddition.reindex,hb,ha]
    rfl

end
end QLDPCEncoding.TailProjection
