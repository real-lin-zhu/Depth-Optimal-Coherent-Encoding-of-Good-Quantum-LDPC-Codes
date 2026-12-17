import QLDPCEncoding.TablePass
import QLDPCEncoding.AddressBlocks
import QLDPCEncoding.FastKernel
import QLDPCEncoding.InverseListing

namespace QLDPCEncoding.InverseListing
open FastLine TailProjection AdditiveFFT
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {n r m : ℕ}

def grouped {A K : Type} {d : ℕ} (jo : Fin d ≃ A) (layout : A × K ≃ I × G) (e : Finset (Fin m) ≃ K)
    (order : Fin n ≃ I × G) (rows : Fin r ≃ I) (data : Vector (Vector Bit n) r) :=
  tableLookup (cardOrder (Equiv.refl (Fin m))) jo fun i j t =>
    let p := layout (i,e t)
    let q := layout (j,e ∅)
    read order data[rows.symm q.1] (p.1,p.2*q.2⁻¹)

noncomputable section
open AddressBlocks
variable {J K : Type} [Fintype J] [DecidableEq J] [Group K] [Fintype K] [DecidableEq K]

omit [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G] [DecidableEq K] [DecidableEq J] in
theorem grouped_eq (jo : Fin (Fintype.card J) ≃ J) (layout : J × K ≃ I × G) (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (e : Finset (Fin m) ≃ K) (he : e ∅ = 1)
    (M : Matrix I I (MonoidAlgebra Bit G)) (data : Vector (Vector Bit n) r)
    (hd : ∀ i j g, read order data[rows.symm j] (i,g) = (M i j).coeff g) :
    grouped jo layout e order rows data =
      inputs e (block layout M) (cardOrder (Equiv.refl (Fin m))) := by
  unfold grouped inputs
  rw [tableLookup_eq]
  funext i j
  congr 1
  funext t
  simp only [he,hd]
  rfl

variable (E : Subgroup G)
open DegreeCorrection
set_option maxHeartbeats 1200000 in
theorem fromColumns [Nonempty I] (order : Fin n ≃ I × G) (rows : Fin r ≃ I) (hG : IsPGroup 2 G) (htwo : ∀ g : E, g ^ 2 = 1)
    (two : ∀ g : K, g ^ 2 = 1)
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (hu : M.val.map (augmentation (E := G)) = 1) (m k : ℕ)
    (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (layout : J × K ≃ I × G) (hlayout : RightCoordinates layout)
    (jo : Fin (Fintype.card J) ≃ J) (go : VisitOrder G)
    (ts : List (TranslationTerm I I G)) (ht : ts.Perm (translationTerms M.val))
    (gen : Fin m → K) (e : Finset (Fin m) ≃ K)
    (he : letI := commOfSquare two
          ∀ s, e s = ∏ i ∈ s, gen i) :
    let l := solveBudget (Fintype.card J) m (2^(k+1)) (lowSet m (2^(k+1))).card
    let h := solveBudget (Fintype.card J) m (2^(k+1)) (highSet m (2^(k+1))).card
    let size := Fintype.card (J × K)
    let z := 2^(k+1)
    let u := sparseCost M.val
    let A := reduce J K (block layout M.val)
    let hq := Nat.card (G ⧸ E)
    let a := columns order rows ts (2^(Nat.log 2 (2*(r*hq))+1)-1)
    let x := grouped jo layout e order rows a.value
    a.work ≤ r*(n*(1+4*r*hq*(ts.length+1))) ∧
    ∃ result, kernelLayers k hz layout jo e go ts x = some result ∧
    (∀ j : ℕ, A ^ (2 ^ j : ℕ) = 1 → Issued (result.1 j) (regularLine (M⁻¹).val)
      (correctionCost size u l (u.power size (2^j*z)) h)) ∧
    (∀ (B : Matrix J J Bit) (b : Cost) (r : TailImage J), A * B = 1 → Issued r B.mulVecLin b →
      let v : Cost := ⟨Fintype.card K*b.gates,b.depth,Fintype.card K*b.work⟩
      Issued (result.2 r) (regularLine (M⁻¹).val)
        (correctionCost size u l (((v.thenDo u size).power size z).thenDo v size) h)) := by
  have hm := (ht.map TranslationTerm.matrix).sum_eq.trans (sum_translationTerms_matrix _)
  obtain ⟨hw,hd⟩ := inverseCoefficients order rows E hG htwo M hu ts hm
  have h0 : e ∅ = 1 := by
    let := commOfSquare two
    simpa using he ∅
  refine ⟨hw,?_⟩
  dsimp only
  rw [grouped_eq jo layout order rows e h0 _ _ hd]
  exact layoutIssued two M m k hz hgap layout (unit layout hlayout M)
    (acts layout hlayout M.val) (acts layout hlayout (M⁻¹).val) jo go ts ht gen e he

end
end QLDPCEncoding.InverseListing
