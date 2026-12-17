import QLDPCEncoding.KernelBudget
import QLDPCEncoding.QuotientPeriod
import QLDPCEncoding.OppositeRegular

namespace QLDPCEncoding.FastLine
open DegreeCorrection
noncomputable section
variable {G H I : Type} [Group G] [Fintype G] [DecidableEq G]
  [Group H] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable (E : Subgroup G) [E.Normal] (e : (G ⧸ E) ≃* H)
local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _
local notation "R" => I × (G ⧸ E)

def push : MonoidAlgebra Bit G →ₐ[Bit] MonoidAlgebra Bit H :=
  MonoidAlgebra.mapDomainAlgHom Bit Bit (e.toMonoidHom.comp (QuotientGroup.mk' E))

def projectPivot (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :=
  Units.map (push E e).toRingHom.mapMatrix.toMonoidHom M

theorem support_project (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    (translationTerms (projectPivot E e M).val).length ≤ (translationTerms M.val).length := by
  rw [length_translationTerms,length_translationTerms]
  let f := e.toMonoidHom.comp (QuotientGroup.mk' E)
  let t := fun p : I × I × G => (p.1,p.2.1,f p.2.2)
  apply le_trans _ (Finset.card_image_le (s := translationSupport M.val) (f := t))
  apply Finset.card_le_card
  rintro ⟨i,j,h⟩ hh
  rw [mem_translationSupport] at hh
  have hm : h ∈ ((M.val i j).coeff.mapDomain f).support := Finsupp.mem_support_iff.mpr hh
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
  exact Finset.mem_image.mpr ⟨(i,j,g),(mem_translationSupport _ _ _ _).mpr
    (Finsupp.mem_support_iff.mp hg),rfl⟩

theorem quotientRow (x : MonoidAlgebra Bit G) (y : Bits (G ⧸ E)) (q : G ⧸ E) :
    (∑ b, quotientRegular E (quotientAlgebra E x) q b * y b) =
    leftCoefficient (push E e x) (y ∘ e.symm) (e q) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    have ha : push E e (MonoidAlgebra.of Bit G a) =
        MonoidAlgebra.of Bit H (e (QuotientGroup.mk' E a)) := MonoidAlgebra.mapDomain_single
    rw [quotientAlgebra_of,quotientRegular,MonoidAlgebra.lift_of,ha,leftCoefficient_of]
    simp only [MonoidHom.comp_apply, Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    change (∑ b, (if b ∈ some ((QuotientGroup.mk' E a)⁻¹ * q) then (1:Bit) else 0) * y b) =
      y (e.symm ((e (QuotientGroup.mk' E a))⁻¹ * e q))
    simp [ite_mul,eq_comm]
  | add x y hx hy =>
    simp only [map_add,Matrix.add_apply,add_mul,Finset.sum_add_distrib,hx,hy,
      LinearMap.add_apply,Pi.add_apply]
  | smul r x hx =>
    simp only [map_smul,Matrix.smul_apply,smul_mul_assoc,← Finset.smul_sum,hx,
      LinearMap.smul_apply,Pi.smul_apply]

theorem projectedInverse (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (a : Cost)
    (h : Implements (regularLine ((projectPivot E e M)⁻¹).val) a) :
    Implements (reduce R E (expandedRegular E (M⁻¹).val)).mulVecLin a := by
  apply h.renumber ((Equiv.refl I).prodCongr e.symm.toEquiv)
  rintro x ⟨i,b⟩
  rw [regularLine_eq_blockLine,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type]
  change (∑ j : I, ∑ q, augmentation (cosetRegular E ((M⁻¹).val i j) (e.symm b) q) * x (j,q)) =
    ∑ j : I, leftCoefficient (push E e ((M⁻¹).val i j)) (fun a => x (j,e.symm a)) b
  apply Finset.sum_congr rfl
  intro j _
  have hh := quotientRow E e ((M⁻¹).val i j) (fun q => x (j,q)) (e.symm b)
  rw [e.apply_symm_apply,← augmentation_cosetRegular] at hh
  exact hh

theorem push_normalized (M : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (h : reduce I G M.val = 1) : reduce I H (projectPivot E e M).val = 1 := by
  rw [← h]
  ext i j
  change augmentation (push E e (M.val i j)) = augmentation (M.val i j)
  induction M.val i j using MonoidAlgebra.induction_on with
  | of a =>
    have ha : push E e (MonoidAlgebra.of Bit G a) =
        MonoidAlgebra.of Bit H (e (QuotientGroup.mk' E a)) := MonoidAlgebra.mapDomain_single
    rw [ha,augmentation_of,augmentation_of]
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul r x hx => simp only [map_smul,hx]

variable [Nonempty I]
local instance : Fintype E := Fintype.ofFinite _

theorem recursiveCircuit (two : ∀ g : E, g ^ 2 = 1)
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (m k d i f depth : ℕ)
    (hcard : Fintype.card E = 2^m) (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (hl : 64 ≤ Nat.clog 2 (m+2)) (hr : Fintype.card I * Fintype.card H ≤ m^2)
    (hs : (translationTerms M.val).length ≤ d)
    (prev : Realized (projectPivot E e M) i (d*(Fintype.card I * Fintype.card H)*f) depth)
    (hd : 2^(k+1)*depth ≤ d*m) :
    Realized M (i+1) (factor d*(Fintype.card I*Fintype.card G*2^(k+1)*(1+f))) (factor d*m) := by
  have hc : Fintype.card R = Fintype.card I * Fintype.card H := by
    rw [Fintype.card_prod,Fintype.card_congr e.toEquiv]
  obtain ⟨b,hb,hw,hg,ht⟩ := prev
  refine (realizedKernel E two M m k d hcard hz hgap hl (hc.trans_le hr) hs).2
    _ b i f ?_ (projectedInverse E e M b hb) (by rw [hc]; exact hw.bound) (by rwa [hc])
    ((Nat.mul_le_mul_left _ ht).trans hd)
  let F := (augmentation (E := E)).toRingHom.mapMatrix.comp (expandedRegular (I := I) E)
  change F M.val * F (M⁻¹).val = 1
  rw [← map_mul,Units.mul_inv,map_one]

end
end QLDPCEncoding.FastLine
