import QLDPCEncoding.FastLine
import Mathlib.Algebra.Module.ZMod
import QLDPCEncoding.AugmentationTrial
import QLDPCEncoding.AugmentationWords
import QLDPCEncoding.TailEvaluation
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace QLDPCEncoding.TailProjection
open Finset TailEvaluation DegreeCorrection
noncomputable section
variable {I G J : Type} [Fintype I] [DecidableEq I] [CommGroup G] [Fintype G]
  (gen : I → G) (e : Finset I ≃ G)

def mon (s : Finset I) := ∏ i ∈ s, augmentationDifference (gen i)

def read (x : MonoidAlgebra Bit G) (s : Finset I) := upper univ (fun t => x.coeff (e t)) s

def select (D : Finset (Finset I)) : Module.End Bit (MonoidAlgebra Bit G) where
  toFun x := ∑ s ∈ D, read e x s • mon gen s
  map_add' x y := by
    simp only [read,upper,MonoidAlgebra.coeff_add,Finsupp.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [← add_smul,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro t _
    split <;> simp
  map_smul' r x := by
    simp only [read,upper,MonoidAlgebra.coeff_smul_apply,RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro s _
    rw [← smul_assoc]
    congr 1
    rw [smul_sum]
    apply sum_congr rfl
    intro t _
    split <;> simp

variable (he : ∀ s, e s = ∏ i ∈ s, gen i) (hg : ∀ i, gen i ^ 2 = 1)

include he in
omit [Fintype G] [Fintype I] in
theorem raw (s t : Finset I) : (mon gen s).coeff (e t) = if t ⊆ s then 1 else 0 := by
  classical
  simp only [mon,augmentationDifference_eq_add,prod_add_one,← map_prod,← he,
    MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  change (∑ a ∈ s.powerset, (MonoidAlgebra.single (e a) (1 : Bit)).coeff (e t)) = _
  simp [Finsupp.single_apply]

include he in
omit [Fintype G] in
theorem readMon (s t : Finset I) : read e (mon gen s) t = if t = s then 1 else 0 := by
  let v : Bits (Finset I) := fun a => if a = s then 1 else 0
  have hv : (fun u => (mon gen s).coeff (e u)) = upper univ v := by
    funext u
    rw [raw gen e he]
    unfold upper
    rw [sum_eq_single s]
    · simp [v]
    · intro a _ ha; simp [v,ha]
    · simp
  unfold read
  rw [hv]
  exact involutive univ (by intros; exact mem_univ _) _ t (mem_univ _)

include he in
omit [Fintype G] in
theorem selectMon (D : Finset (Finset I)) (s : Finset I) :
    select gen e D (mon gen s) = if s ∈ D then mon gen s else 0 := by
  change ∑ t ∈ D, read e (mon gen s) t • mon gen t = _
  simp [readMon gen e he,ite_smul]

include hg in
omit [Fintype G] [Fintype I] in
theorem word (l : List I) :
    augmentationWord gen l = 0 ∨
    (l.Nodup ∧ augmentationWord gen l = mon gen l.toFinset) := by
  induction l with
  | nil => right; simp [mon]
  | cons i l ih =>
    rw [augmentationWord_cons]
    rcases ih with h|⟨hn,h⟩
    · left; rw [h,mul_zero]
    by_cases hi : i ∈ l
    · left
      rw [h,mon,← mul_prod_erase _ _ (show i ∈ l.toFinset by simp [hi]),← mul_assoc,
        ← pow_two,augmentationDifference_square,hg,augmentationDifference_one,zero_mul]
    · right
      exact ⟨List.nodup_cons.mpr ⟨hi,hn⟩,by simp [h,mon,hi]⟩

include he hg in
omit [Fintype I] [Fintype G] in
theorem inductionOn (k : ℕ) (S : Submodule Bit (MonoidAlgebra Bit G))
    (hm : ∀ s : Finset I, k ≤ s.card → mon gen s ∈ S)
    {x : MonoidAlgebra Bit G} (hx : x ∈ augmentationIdeal G ^ k) : x ∈ S := by
  have all (g : G) : ∃ l : List I, (l.map gen).prod = g := by
    obtain ⟨s,rfl⟩ := e.surjective g
    exact ⟨s.toList,by rw [← List.prod_toFinset _ (nodup_toList _),toList_toFinset,he]⟩
  have hs := augmentationIdeal_pow_mem_wordSpan gen (fun _ => 1) (by simp) all k hx
  apply (Submodule.span_le.mpr _ : augmentationWordSpan gen (fun _ => 1) k ≤ S) hs
  rintro _ ⟨l,hk,rfl⟩
  rcases word gen hg l with h|⟨hn,h⟩
  · rw [h]; exact S.zero_mem
  · rw [h]
    apply hm
    simpa [List.toFinset_card_of_nodup hn,augmentationWordWeight] using hk

omit [Fintype G] [Fintype I] in
theorem monMem (s : Finset I) (a : ℕ) (ha : a ≤ s.card) :
    mon gen s ∈ augmentationIdeal G ^ a := by
  have h := augmentationWord_mem_power gen (fun _ => 1)
    (fun i => by rw [pow_one]; exact augmentationDifference_mem _) s.toList
  apply (Ideal.pow_le_pow_right ha : augmentationIdeal G ^ s.card ≤ augmentationIdeal G ^ a)
  unfold augmentationWord at h
  rw [← List.prod_toFinset _ (nodup_toList _),toList_toFinset] at h
  simpa [mon,augmentationWordWeight] using h

def project (J : Type) (D : Finset (Finset I)) : Module.End Bit (Line J G) :=
  lineOfCoefficients.toLinearMap.comp
    ((LinearMap.pi fun j => (select gen e D).comp (LinearMap.proj j)).comp
      lineOfCoefficients.symm.toLinearMap)

theorem coordinates (D : Finset (Finset I)) (x : Line J G) (j : J) :
    lineOfCoefficients.symm (project gen e J D x) j =
      select gen e D (lineOfCoefficients.symm x j) := by
  unfold project
  simp

include he hg in
theorem low (a : ℕ) (x : Line J G) :
    x + project gen e J (univ.filter fun s => s.card < a) x ∈ degree J G a := by
  intro j
  rw [map_add,Pi.add_apply,coordinates]
  let D := univ.filter fun s : Finset I => s.card < a
  let F : Module.End Bit (MonoidAlgebra Bit G) := 1 + select gen e D
  let S := ((augmentationIdeal G ^ a).restrictScalars Bit).comap F
  apply inductionOn gen e he hg 0 S _ (x := lineOfCoefficients.symm x j) (by simp)
  intro s _
  change mon gen s + select gen e D (mon gen s) ∈ augmentationIdeal G ^ a
  rw [selectMon gen e he]
  split
  · rw [binary_add_self]; exact Submodule.zero_mem _
  · rename_i hn
    rw [add_zero]
    apply monMem
    simpa [D] using hn

include he hg in
theorem high (a : ℕ) (x : Line J G) (hx : x ∈ degree J G a) :
    project gen e J (univ.filter fun s => a ≤ s.card) x = x := by
  apply lineOfCoefficients.symm.injective
  funext j
  rw [coordinates]
  let D := univ.filter fun s : Finset I => a ≤ s.card
  apply inductionOn gen e he hg a (LinearMap.eqLocus (select gen e D) LinearMap.id) _ (hx j)
  intro s hs
  change select gen e D (mon gen s) = mon gen s
  rw [selectMon gen e he,if_pos (show s ∈ D by simp [D,hs])]

include he in
theorem expansion (D : Finset (Finset I)) (x : Line J G) (j : J) (t : Finset I) :
    project gen e J D x (j,e t) =
      upper D (upper univ (fun s => x (j,e s))) t := by
  rw [← lineOfCoefficients_symm_coeff (project gen e J D x) j (e t),coordinates]
  change (∑ s ∈ D, read e (lineOfCoefficients.symm x j) s • mon gen s).coeff (e t) = _
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro s _
  rw [MonoidAlgebra.coeff_smul_apply,raw gen e he]
  split <;> simp [read]

def indicators : Finset I ≃ Bits I where
  toFun s := fun i => if i ∈ s then 1 else 0
  invFun x := univ.filter fun i => x i = 1
  left_inv s := by ext i; simp
  right_inv x := by
    funext i
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ b : Bit, (if b = 1 then 1 else 0) = b by decide) (x i)

theorem basis (two : ∀ g : G, g ^ 2 = 1) :
    ∃ (m : ℕ) (u : Fin m → G) (p : Finset (Fin m) ≃ G), ∀ s, p s = ∏ i ∈ s, u i := by
  classical
  let _ : Module Bit (Additive G) :=
    AddCommGroup.zmodModule (n := 2) (fun x : Additive G => by
      rw [two_nsmul]
      exact (show x.toMul * x.toMul = 1 by rw [← pow_two,two]))
  let m := Module.finrank Bit (Additive G)
  let b := (Module.finBasis Bit (Additive G)).equivFun.symm
  let p := (indicators (I := Fin m)).trans (b.toEquiv.trans Additive.toMul)
  refine ⟨m,fun i => (b (Pi.single i 1)).toMul,p,fun s => ?_⟩
  have he : indicators s = ∑ i ∈ s, (Pi.single i 1 : Bits (Fin m)) := by
    funext i
    simp [indicators,Finset.sum_apply,Pi.single_apply]
  change (b (indicators s)).toMul = _
  rw [he,map_sum]
  simp

end
end QLDPCEncoding.TailProjection
