import QLDPCEncoding.AddressBlocks
import QLDPCEncoding.FastKernel

namespace QLDPCEncoding.AddressBlocks
noncomputable section
open DegreeCorrection
variable {G H K I : Type} [Group G] [Group H] [Group K] [Fintype K]
  (p : G →* H) (f : H × K ≃ G) (hp : ∀ x, p (f x) = x.1)

theorem total (x : MonoidAlgebra Bit K) : augmentation x = ∑ u, x.coeff u := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [augmentation_of]
    change 1 = ∑ u, Finsupp.single a (1:Bit) u
    simp [Finsupp.single_apply]
  | add x y hx hy => simp [hx,hy,Finset.sum_add_distrib]
  | smul c x hx => simp [hx,Finset.mul_sum]

include hp in
theorem fiber (x : MonoidAlgebra Bit G) (a b : H) :
    (MonoidAlgebra.mapDomainAlgHom Bit Bit p x).coeff (a*b⁻¹) =
      ∑ u, x.coeff (f (a,u) * (f (b,1))⁻¹) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have hg : MonoidAlgebra.mapDomainAlgHom Bit Bit p (MonoidAlgebra.of Bit G g) =
        MonoidAlgebra.of Bit H (p g) := MonoidAlgebra.mapDomain_single
    rw [hg]
    change Finsupp.single (p g) (1:Bit) (a*b⁻¹) =
      ∑ u, Finsupp.single g (1:Bit) (f (a,u)*(f (b,1))⁻¹)
    obtain ⟨⟨c,v⟩,hv⟩ := f.surjective (g*f (b,1))
    have hc : c = p g * b := by rw [← show p (f (c,v)) = c from hp _,hv,map_mul,hp]
    have h (u : K) : g = f (a,u)*(f (b,1))⁻¹ ↔ c = a ∧ v = u := by
      rw [eq_mul_inv_iff_mul_eq,← hv,f.injective.eq_iff,Prod.mk.injEq]
    by_cases hca : c = a <;> simp [Finsupp.single_apply,h,eq_mul_inv_iff_mul_eq,← hc,hca]
  | add x y hx hy =>
    rw [map_add]
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,hx,hy,Finset.sum_add_distrib]
  | smul c x hx =>
    rw [map_smul]
    simp only [MonoidAlgebra.coeff_smul,Finsupp.smul_apply,hx,Finset.smul_sum]

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

def rows (I : Type) (f : H × K ≃ G) : (I × H) × K ≃ I × G :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl I).prodCongr f)

include hp in
theorem reduced (M : Matrix I I (MonoidAlgebra Bit G)) :
    (reduce (I × H) K (block (rows I f) M)).mulVecLin =
      regularLine (M.map (MonoidAlgebra.mapDomainAlgHom Bit Bit p)) := by
  let D := reduce (I × H) K (block (rows I f) M)
  let B := M.map (MonoidAlgebra.mapDomainAlgHom Bit Bit p)
  have he (q : I × H) : D.mulVecLin (Pi.single q 1) = regularLine B (Pi.single q 1) := by
    obtain ⟨j,b⟩ := q
    funext r
    obtain ⟨i,a⟩ := r
    have he' := entry B (i,a) (j,b)
    rw [Subsingleton.elim (fun a b : H => Classical.propDecidable (a = b)) (inferInstance : DecidableEq H)] at he'
    rw [he']
    change D.mulVec (Pi.single (j,b) 1) (i,a) = _
    rw [Matrix.mulVec_single]
    simp only [MulOpposite.op_one,one_smul]
    change augmentation (block (rows I f) M (i,a) (j,b)) =
      (MonoidAlgebra.mapDomainAlgHom Bit Bit p (M i j)).coeff (a*b⁻¹)
    rw [total,fiber p f hp]
    rfl
  apply LinearMap.ext
  intro x
  have hx : x = ∑ q, x q • Pi.single q (1:Bit) := by
    funext r
    simp [Finset.sum_apply,Pi.single_apply]
  change D.mulVecLin x = regularLine B x
  rw [hx]
  simp only [map_sum,map_smul,he]

include hp in
theorem quotientInverse [Fintype G] [DecidableEq G]
    (hf : RightCoordinates (rows I f)) (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    ∃ B : Matrix (I × H) (I × H) Bit,
      reduce (I × H) K (block (rows I f) M.val) * B = 1 ∧
      B.mulVecLin = regularLine ((M⁻¹).val.map (MonoidAlgebra.mapDomainAlgHom Bit Bit p)) := by
  refine ⟨reduce (I × H) K (block (rows I f) (M⁻¹).val),?_,reduced p f hp _⟩
  rw [← map_mul,cancel _ hf M.val (M⁻¹).val M.val_inv,map_one]

end
end QLDPCEncoding.AddressBlocks
