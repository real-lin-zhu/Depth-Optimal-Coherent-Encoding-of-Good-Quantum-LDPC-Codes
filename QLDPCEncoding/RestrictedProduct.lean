import QLDPCEncoding.TailProjection
import QLDPCEncoding.OrderedTranspose
import QLDPCEncoding.WireOrder
import QLDPCEncoding.RankedConvolution
import QLDPCEncoding.BooleanCircuit

namespace QLDPCEncoding.TailProjection
open Finset TailEvaluation DegreeCorrection
noncomputable section

variable {I G J : Type} [Fintype I] [DecidableEq I] [CommGroup G] [Fintype G]
  (gen : I → G) (e : Finset I ≃ G)
  (he : ∀ s, e s = ∏ i ∈ s, gen i) (hg : ∀ i, gen i ^ 2 = 1)

def coord (s : Finset I) : MonoidAlgebra Bit G →ₗ[Bit] Bit where
  toFun x := read e x s
  map_add' x y := by
    simp only [read,upper,MonoidAlgebra.coeff_add,Finsupp.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  map_smul' r x := by
    simp only [read,upper,MonoidAlgebra.coeff_smul_apply,RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro t _
    split <;> simp

include hg in
omit [Fintype G] [Fintype I] in
theorem monProduct (s t : Finset I) :
    mon gen s * mon gen t = if Disjoint s t then mon gen (s ∪ t) else 0 := by
  split
  · rename_i h
    exact (prod_union h).symm
  · rename_i h
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
    unfold mon
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hj,mul_mul_mul_comm,
      ← pow_two,augmentationDifference_square,hg,augmentationDifference_one,zero_mul]

include he hg in
omit [Fintype G] in
theorem shift (x : MonoidAlgebra Bit G) (s t : Finset I) :
    coord e s (x * mon gen t) = if t ⊆ s then coord e (s \ t) x else 0 := by
  let A := (coord e s).comp (LinearMap.mulRight Bit (mon gen t))
  let B := if t ⊆ s then coord e (s \ t) else 0
  suffices A x = B x by
    unfold B at this
    change coord e s (x * mon gen t) = _ at this
    split <;> rename_i h <;> simp only [h,if_true,if_false,LinearMap.zero_apply] at this <;> exact this
  apply inductionOn gen e he hg 0 (LinearMap.eqLocus A B) _ (x := x) (by simp)
  intro u _
  change coord e s (mon gen u * mon gen t) = B (mon gen u)
  rw [monProduct gen hg]
  have h₁ : Disjoint u t → s = u ∪ t → t ⊆ s ∧ s \ t = u := by
    intro h e'
    rw [e']
    exact ⟨subset_union_right,by ext i; simp; grind [Finset.disjoint_left]⟩
  have h₂ : t ⊆ s → s \ t = u → Disjoint u t ∧ s = u ∪ t := by
    intro h e'
    rw [← e']
    exact ⟨sdiff_disjoint,(sdiff_union_of_subset h).symm⟩
  have hm : ∀ a b, coord e a (mon gen b) = if a = b then 1 else 0 :=
    fun a b => readMon gen e he b a
  unfold B
  split_ifs <;> simp only [map_zero,LinearMap.zero_apply,hm] <;> try split_ifs
  all_goals tauto

include he hg in
omit [Fintype G] in
theorem compressed (D : Finset (Finset I)) (x y : MonoidAlgebra Bit G) (s : Finset I) :
    coord e s (x * select gen e D y) =
      ∑ t ∈ D, (if t ⊆ s then read e x (s \ t) else 0) * read e y t := by
  change coord e s (x * ∑ t ∈ D, read e y t • mon gen t) = _
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_smul_comm,map_smul,shift gen e he hg,smul_eq_mul,mul_comm]
  rfl

include he hg in
omit [Fintype G] in
theorem rankedSolve (a : ℕ) (x y : MonoidAlgebra Bit G) (s : Finset I) (hs : s.card < a) :
    coord e s (x * select gen e (univ.filter fun t => t.card < a) y) =
      (∑ u ∈ s.powerset, ranked (read e y) u * ranked (read e x) u).coeff s.card := by
  rw [compressed gen e he hg,rankedProduct]
  symm
  apply sum_congr_of_eq_on_inter
  · intro t ht hn
    apply (hn _).elim
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (card_le_card (mem_powerset.mp ht)) hs⟩
  · intro t _ hn
    rw [if_neg (mt mem_powerset.mpr hn),zero_mul]
  · intro t ht _
    rw [if_pos (mem_powerset.mp ht),mul_comm]

variable (D : Finset (Finset I))
def extract (J : Type) : Line J G →ₗ[Bit] Bits (J × D) :=
  LinearMap.pi fun p => (coord e p.2.val).comp
    ((LinearMap.proj p.1).comp lineOfCoefficients.symm.toLinearMap)

def synth (J : Type) : Bits (J × D) →ₗ[Bit] (J → MonoidAlgebra Bit G) :=
    { toFun := fun x j => ∑ t : D, x (j,t) • mon gen t.val
      map_add' := by intro x y; funext j; simp [add_smul,sum_add_distrib]
      map_smul' := by intro c x; funext j; simp [smul_sum,mul_smul] }

def expand (J : Type) : Bits (J × D) →ₗ[Bit] Line J G :=
  lineOfCoefficients.toLinearMap.comp (synth gen D J)

theorem factor (J : Type) : project gen e J D = (expand gen D J).comp (extract e D J) := by
  apply LinearMap.ext
  intro x
  apply lineOfCoefficients.symm.injective
  funext j
  rw [coordinates]
  simp only [expand,synth,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.coe_mk,AddHom.coe_mk]
  change (∑ t ∈ D, read e (lineOfCoefficients.symm x j) t • mon gen t) = _
  rw [← sum_attach]
  rfl

variable [Fintype J] [DecidableEq J]
def inner (M : Matrix J J (MonoidAlgebra Bit G)) :=
  (extract e D J).comp ((regularLine M).comp (expand gen D J))

include he hg in
omit [DecidableEq J] in
theorem entries (M : Matrix J J (MonoidAlgebra Bit G)) (x : Bits (J × D)) (j : J) (s : D) :
    inner gen e D M x (j,s) = ∑ i : J, ∑ t : D,
      (if t.val ⊆ s.val then read e (M j i) (s.val \ t.val) else 0) * x (i,t) := by
  change coord e s.val (lineOfCoefficients.symm (lineOfCoefficients
    (M.mulVec (lineOfCoefficients.symm (expand gen D J x)))) j) = _
  rw [LinearEquiv.symm_apply_apply]
  simp only [expand,synth,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.coe_mk,AddHom.coe_mk,Matrix.mulVec,dotProduct,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_smul_comm,map_smul,shift gen e he hg,smul_eq_mul,mul_comm]
  rfl

theorem factorInverse (U : (Matrix J J (MonoidAlgebra Bit G))ˣ) :
    restricted U (project gen e J D) =
      (expand gen D J).comp ((inner gen e D (U⁻¹).val).comp (extract e D J)) := by
  rw [factor gen e D J]
  rfl

open FastLine

variable [DecidableEq G]

set_option synthInstance.maxSize 4096 in
/-- The intermediate registers in both compositions are indexed only by
the retained coefficients. The constituent costs include their cleanup. -/
theorem compile (U : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (X : CleanAddition (extract e D J) A)
    (Y : CleanAddition (inner gen e D (U⁻¹).val) B)
    (Z : CleanAddition (expand gen D J) C) :
    let n := Fintype.card (J × D)
    ∃ P : CleanAddition (restricted U (project gen e J D))
        ((J × D) ⊕ A ⊕ (J × D) ⊕ B ⊕ C),
      P.layers.flatten.length ≤ 2*X.layers.flatten.length +
        (2*Y.layers.flatten.length + Z.layers.flatten.length) ∧
      P.layers.length ≤ 2*X.layers.length + (2*Y.layers.length + Z.layers.length) ∧
      Fintype.card ((J × D) ⊕ A ⊕ (J × D) ⊕ B ⊕ C) ≤
        n + (Fintype.card A + (n + (Fintype.card B + Fintype.card C))) ∧
      P.layers = CleanAddition.composeLayers X.layers
        (CleanAddition.composeLayers Y.layers Z.layers) := by
  intro n
  rw [factorInverse]
  refine ⟨X.compose (Y.compose Z),?_,?_,?_,rfl⟩
  · rw [(X.compose_resources _).1,(Y.compose_resources _).1]
  · rw [(X.compose_resources _).2,(Y.compose_resources _).2]
  · simp only [Fintype.card_sum,n,le_refl]

open QEC.Coding

omit [Fintype I] in
theorem evalSingle (t : D) (s : Finset I) :
    evaluation D (Pi.single t 1) s = if t.val ⊆ s then 1 else 0 := by
  change ∑ u ∈ s.powerset, pad D (Pi.single t 1) u = _
  have hv (u : Finset I) : pad D (Pi.single t 1) u = if u = t.val then 1 else 0 := by
    unfold pad
    split
    · simp [Pi.single_apply,Subtype.ext_iff]
    · rename_i h
      rw [if_neg (by rintro rfl; exact h t.property)]
  simp [hv]

theorem evalRead (x : Bits (Finset I)) (t : D) :
    transpose (evaluation D) x t = upper univ x t.val := by
  have h := wordPairing_wordLinearMapTranspose (transpose (evaluation D)) (Pi.single t 1) x
  change wordPairing (transpose (transpose (evaluation D)) (Pi.single t 1)) x =
    wordPairing (Pi.single t 1) (transpose (evaluation D) x) at h
  rw [transpose_transpose] at h
  simpa [wordPairing_apply,dotProduct,Pi.single_apply,evalSingle,upper,ite_mul] using h.symm

variable {W : Type} [DecidableEq W] [Fintype W]

def repeatRows {X Y Z A B : Type} (o : VisitOrder J)
    (a : J × X ≃ A) (b : J × Y ≃ B)
    (ls : List (List (CNOT (AdditionWires X Y Z)))) :=
  let d := (Equiv.prodSumDistrib J X (Y ⊕ Z)).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib J Y Z))
  CNOT.embedLayers (a.sumCongr (b.sumCongr (Equiv.refl (J × Z)))).toEmbedding
    (CNOT.embedLayers d.toEmbedding (CNOT.parallelOn o.items ls))

def extractRows (o : VisitOrder J) (r : VisitOrder D) (s : VisitOrder (Finset I))
    (ls : List (List (CNOT (AdditionWires D (Finset I) W)))) :=
  repeatRows o ((Equiv.refl J).prodCongr e) (Equiv.refl (J × D))
    (BorrowedReadout.transposeRows r s ls)

omit [CommGroup G] in
theorem extractCircuit (J : Type) [Fintype J] [DecidableEq J]
    (o : VisitOrder J) (r : VisitOrder D) (s : VisitOrder (Finset I))
    (A : CleanAddition (evaluation D) W) :
    ∃ P : CleanAddition (extract e D J) (J × BorrowedReadout.Bank (Finset I) D W),
      P.layers.flatten.length = Fintype.card J *
        (4*A.layers.flatten.length + 2 * Fintype.card (Finset I) + 2 * Fintype.card D) ∧
      P.layers.length = 4*A.layers.length + 4 ∧ P.layers = extractRows e D o r s A.layers := by
  obtain ⟨B,hg,hd,hl⟩ := BorrowedReadout.orderedTranspose r s A
  let u := (Equiv.refl J).prodCongr e
  let v := Equiv.refl (J × D)
  have h : extract e D J = (LinearEquiv.funCongrLeft Bit Bit v.symm).toLinearMap.comp
      ((CleanAddition.fiberMap J (transpose (evaluation D))).comp
        (LinearEquiv.funCongrLeft Bit Bit u).toLinearMap) := by
    apply LinearMap.ext
    intro x
    funext p
    exact (evalRead D (fun s => x (p.1,e s)) p.2).symm
  rw [h]
  let F := B.parallelOn o.items o.unique o.all
  obtain ⟨a,b⟩ := F.reindex_resources u v
  obtain ⟨c,d⟩ := B.parallelOn_resources o.items o.unique o.all
  have hn : o.items.length = Fintype.card J := (AdditiveFFT.WireOrder.labels o).length
  refine ⟨F.reindex u v,a.trans (c.trans (by rw [hn,hg])),b.trans (d.trans hd),?_⟩
  simp only [F,CleanAddition.reindex,CleanAddition.parallelOn,hl]
  rfl

def dual := univ.filter fun s : Finset I => sᶜ ∈ D

def flip : ↥(dual D) ≃ ↥D where
  toFun s := ⟨s.valᶜ,(mem_filter.mp s.property).2⟩
  invFun t := ⟨t.valᶜ,by simp [dual,t.property]⟩
  left_inv _ := Subtype.ext (compl_compl _)
  right_inv _ := Subtype.ext (compl_compl _)

def reverseIndex : Finset I ≃ G := (show Finset I ≃ Finset I from
  ⟨fun s => sᶜ,fun s => sᶜ,fun s => compl_compl s,fun s => compl_compl s⟩).trans e

include he in
omit [DecidableEq G] [DecidableEq J] [Fintype J] in
theorem expand_eval (x : Bits (J × D)) (j : J) (s : Finset I) :
    expand gen D J x (j,reverseIndex e s) =
      evaluation (dual D) (fun t => x (j,flip D t)) s := by
  change (∑ t : D, x (j,t) • mon gen t.val).coeff (e sᶜ) =
    ∑ u ∈ s.powerset, pad (dual D) (fun t => x (j,flip D t)) u
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,← Equiv.sum_comp (flip D)]
  have hp (f : Bits (dual D)) :
      (∑ u ∈ s.powerset, pad (dual D) f u) =
        ∑ u : dual D, if u.val ⊆ s then f u else 0 := by
    have h₁ : (∑ u ∈ s.powerset, pad (dual D) f u) =
        ∑ u ∈ dual D, if u ⊆ s then pad (dual D) f u else 0 := by
      rw [← sum_filter]
      symm
      apply sum_subset
      · intro u hu; exact mem_powerset.mpr (mem_filter.mp hu).2
      · intro u hu hn
        simp [pad,show u ∉ dual D from fun h => hn (mem_filter.mpr ⟨h,mem_powerset.mp hu⟩)]
    rw [h₁,← sum_attach]
    apply sum_congr rfl
    intro u _
    simp [pad,u.property]
  rw [hp]
  apply sum_congr rfl
  intro t _
  rw [MonoidAlgebra.coeff_smul_apply,raw gen e he]
  change _ • (if sᶜ ⊆ t.valᶜ then (1 : Bit) else 0) = _
  simp [compl_le_compl_iff_le]

def expandRows (o : VisitOrder J)
    (ls : List (List (CNOT (AdditionWires (dual D) (Finset I) W)))) :=
  repeatRows o ((Equiv.refl J).prodCongr (flip D)) ((Equiv.refl J).prodCongr (reverseIndex e)) ls

include he in
omit [Fintype W] in
theorem expandCircuit (J : Type) [Fintype J] [DecidableEq J] (o : VisitOrder J)
    (A : CleanAddition (evaluation (dual D)) W) :
    ∃ P : CleanAddition (expand gen D J) (J × W),
      P.layers.flatten.length = Fintype.card J * A.layers.flatten.length ∧
      P.layers.length = A.layers.length ∧ P.layers = expandRows e D o A.layers := by
  let u := (Equiv.refl J).prodCongr (flip D)
  let v := (Equiv.refl J).prodCongr (reverseIndex e)
  have h : expand gen D J = (LinearEquiv.funCongrLeft Bit Bit v.symm).toLinearMap.comp
      ((CleanAddition.fiberMap J (evaluation (dual D))).comp
        (LinearEquiv.funCongrLeft Bit Bit u).toLinearMap) := by
    apply LinearMap.ext
    intro x
    funext p
    obtain ⟨⟨j,s⟩,rfl⟩ := v.surjective p
    change _ = evaluation (dual D) (fun t => x (u ((v.symm (v (j,s))).1,t)))
      (v.symm (v (j,s))).2
    rw [v.symm_apply_apply]
    exact expand_eval gen e he D x j s
  rw [h]
  let F := A.parallelOn o.items o.unique o.all
  obtain ⟨a,b⟩ := F.reindex_resources u v
  obtain ⟨c,d⟩ := A.parallelOn_resources o.items o.unique o.all
  have hn : o.items.length = Fintype.card J := (AdditiveFFT.WireOrder.labels o).length
  exact ⟨F.reindex u v,a.trans (c.trans (by rw [hn])),b.trans d,rfl⟩

end
end QLDPCEncoding.TailProjection
