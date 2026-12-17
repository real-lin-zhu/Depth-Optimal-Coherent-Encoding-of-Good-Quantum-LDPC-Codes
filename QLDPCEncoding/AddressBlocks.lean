import QLDPCEncoding.RegularLineProjection

namespace QLDPCEncoding.AddressBlocks
noncomputable section
variable {I G J K : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
  [Fintype J] [DecidableEq J] [Group K] [Fintype K]

open scoped Classical

theorem entry (M : Matrix I I (MonoidAlgebra Bit G)) (p q : I × G) :
    regularLine M (Pi.single q 1) p = (M p.1 q.1).coeff (p.2*q.2⁻¹) := by
  classical
  obtain ⟨i,g⟩ := p
  obtain ⟨j,h⟩ := q
  have hy : lineOfCoefficients.symm (Pi.single (j,h) (1 : Bit)) =
      Pi.single j (MonoidAlgebra.single h 1) := by
    funext t
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    rw [lineOfCoefficients_symm_coeff]
    by_cases ht : t = j
    · subst t
      simp [Pi.single_apply,Finsupp.single_apply,eq_comm]
    · simp [ht]
  change (M.mulVec (lineOfCoefficients.symm _) i).coeff g = _
  rw [hy,Matrix.mulVec_single]
  simp [MonoidAlgebra.coeff_mul_single_apply]

variable (f : J × K ≃ I × G)

/-- Right multiplication of both addresses by a kernel element leaves
their relative group displacement and both row labels unchanged. -/
structure RightCoordinates : Prop where
  row : ∀ j k, (f (j,k)).1 = (f (j,1)).1
  relative : ∀ i j u v, (f (i,u)).2 * (f (j,v)).2⁻¹ =
    (f (i,u*v⁻¹)).2 * (f (j,1)).2⁻¹

def block (M : Matrix I I (MonoidAlgebra Bit G)) :
    Matrix J J (MonoidAlgebra Bit K) :=
  Matrix.of fun i j => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
    fun u => (M (f (i,u)).1 (f (j,1)).1).coeff ((f (i,u)).2 * (f (j,1)).2⁻¹))

theorem acts (hf : RightCoordinates f) (M : Matrix I I (MonoidAlgebra Bit G))
    (x : Line I G) (p : J × K) :
    regularLine M x (f p) = regularLine (block f M) (x ∘ f) p := by
  classical
  have hs : x = ∑ q : J × K, x (f q) • Pi.single (f q) (1:Bit) := by
    funext z
    obtain ⟨a,rfl⟩ := f.surjective z
    simp [Finset.sum_apply,Pi.single_apply]
  have ht : x ∘ f = ∑ q : J × K, x (f q) • Pi.single q (1:Bit) := by
    funext z
    simp [Finset.sum_apply,Pi.single_apply]
  rw [ht]
  nth_rw 1 [hs]
  rw [map_sum,map_sum,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨j,v⟩ _
  obtain ⟨i,u⟩ := p
  simp only [map_smul,Pi.smul_apply,entry]
  congr 1
  change (M (f (i,u)).1 (f (j,v)).1).coeff _ =
    (M (f (i,u*v⁻¹)).1 (f (j,1)).1).coeff _
  rw [hf.row i u,hf.row j v,hf.row i (u*v⁻¹),hf.relative]

theorem cancel (hf : RightCoordinates f) (M N : Matrix I I (MonoidAlgebra Bit G))
    (h : M*N = 1) : block f M * block f N = 1 := by
  apply regularLine_injective
  rw [regularLine_mul,regularLine_one]
  apply LinearMap.ext
  intro x
  funext p
  let y := x ∘ f.symm
  have hy : y ∘ f = x := by funext q; simp [y]
  have hx := acts f hf M (regularLine N y) p
  have hn : regularLine N y ∘ f = regularLine (block f N) x := by
    funext q
    exact (acts f hf N y q).trans (by rw [hy])
  rw [hn] at hx
  have hh := congrArg (fun A => regularLine A y (f p)) h
  simp only [regularLine_mul,LinearMap.comp_apply,regularLine_one,LinearMap.id_apply] at hh
  exact hx.symm.trans (hh.trans (congrFun hy p))

def unit (hf : RightCoordinates f) (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) :
    (Matrix J J (MonoidAlgebra Bit K))ˣ :=
  ⟨block f M.val,block f (M⁻¹).val,cancel f hf _ _ M.val_inv,cancel f hf _ _ M.inv_val⟩

end
end QLDPCEncoding.AddressBlocks
