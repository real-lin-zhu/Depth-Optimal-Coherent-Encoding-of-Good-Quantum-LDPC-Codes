import QLDPCEncoding.FFTSpecification

namespace QLDPCEncoding.AdditiveFFT.BinaryField

def standard (s : ℕ) : List (Coordinates s) :=
  (List.finRange s).reverse.map (fun i => Pi.single i 1)

variable {s : ℕ} [NeZero s]

/-- The degree and symbol count are the only parameters. -/
def fieldLayers (s b : ℕ) [NeZero s] :=
  fftLayers (modulus s) (Nat.pos_of_ne_zero (NeZero.ne s)) (standard s)
    (List.finRange b) (fun _ => 0)

noncomputable section
open Polynomial
variable [Fact (Irreducible (candidate (modulus s)))]

theorem standard_good : Good (fieldList (standard s)) := by
  let : CharP (Extension s) 2 := charP_of_injective_algebraMap
    (algebraMap Bit (Extension s)).injective 2
  have h := basisList_good (powerCoordinates s) (List.finRange s).reverse
    (by simpa using List.nodup_finRange s)
  simpa only [fieldList,standard,List.map_map,Function.comp_def,basisList] using h

/-- A single concrete list implements evaluation and interpolation
for every polynomial batch with the indicated degree limits. -/
theorem fieldLayers_spec (b : ℕ) :
    let l := fieldList (standard s)
    let e := powerCoordinates s
    let L := fieldLayers s b
    CNOT.ValidLayers L ∧ L.length = s*(s+1) ∧
    L.flatten.length ≤ s*(s+1)*(b*2^s*s) ∧
    ∃ points : Path l ≃ Extension s,
      ∀ (P : Fin b → Polynomial (Extension s)), (∀ d, (P d).natDegree < 2^s) →
        ∃ f : Fin b → Path l → Extension s,
          (∀ d p, (P d).natDegree < rank l p → f d p = 0) ∧
          CNOT.run L.flatten (encode e l f) =
            encode e l (fun d p => (P d).eval (points p)) ∧
          CNOT.run L.flatten.reverse (encode e l (fun d p => (P d).eval (points p))) =
            encode e l f := by
  intro l e L
  let : Fintype (Extension s) := Fintype.ofEquiv _ e.symm.toEquiv
  let : CharP (Extension s) 2 := charP_of_injective_algebraMap
    (algebraMap Bit (Extension s)).injective 2
  have hl : (standard s).length = s := by simp [standard]
  have h : l.length = s := by simp [l,fieldList,hl]
  obtain ⟨points,ht⟩ := fieldTable card l h standard_good
  obtain ⟨hv,hd,hg,hr⟩ := fft_spec (Nat.pos_of_ne_zero (NeZero.ne s))
    (standard s) standard_good (List.finRange b) (List.nodup_finRange _)
    (fun _ => List.mem_finRange _) (fun _ => 0)
  rw [hl] at hd hg
  rw [Fintype.card_fin] at hg
  refine ⟨hv,hd,hg,points,fun P hp => ?_⟩
  choose f hf using fun d => ht (P d) (hp d)
  have he : (fun d => transform l 0 (f d)) = fun d p => (P d).eval (points p) :=
    funext fun d => funext (hf d).2.1
  have hw := hr f
  simp only [map_zero] at hw
  change CNOT.run L.flatten (encode e l f) = encode e l (fun d => transform l 0 (f d)) at hw
  rw [he] at hw
  refine ⟨f,fun d => (hf d).1,hw,?_⟩
  rw [← hw]
  exact CNOT.run_reverse_run _ _

end
end QLDPCEncoding.AdditiveFFT.BinaryField
