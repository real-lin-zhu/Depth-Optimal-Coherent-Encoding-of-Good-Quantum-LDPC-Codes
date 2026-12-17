import QLDPCEncoding.BinaryPolynomial

namespace QLDPCEncoding.AdditiveFFT.BinaryField
open Polynomial TailEvaluation
variable {s : ℕ}

def productBit (a b : Word s) (k : ℕ) : Bit :=
  ∑ i ∈ Finset.range (k+1), bit a i * bit b (k-i)

theorem productBit_eq (a b : Word s) (k : ℕ) :
    productBit a b k = (decode a * decode b).coeff k := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (decode a).coeff i * (decode b).coeff j)]
  simp [productBit,coeff_decode]

def matchesProduct (u a b : Word s) :=
  (List.range (2*s+1)).all fun k =>
    decide ((if k = s then 1 else 0) + bit u k = productBit a b k)

theorem matchesProduct_eq (hs : 0 < s) (u a b : Word s) :
    matchesProduct u a b = true ↔ candidate u = decode a * decode b := by
  have he (k : ℕ) : (if k = s then 1 else 0) + bit u k = (candidate u).coeff k := by
    rw [candidate,coeff_add,coeff_X_pow,coeff_decode]
  simp only [matchesProduct,List.all_eq_true,List.mem_range,decide_eq_true_eq,he,productBit_eq]
  constructor
  · intro h
    ext k
    by_cases hk : k < 2*s+1
    · exact h k hk
    have ha := decode_lt hs a
    have hb := decode_lt hs b
    rw [coeff_eq_zero_of_natDegree_lt (by rw [degree]; omega),
      coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
  · intro h k _
    rw [h]

theorem masks_complete (a : Word s) : a ∈ masks s := by
  obtain ⟨_,h⟩ := selected (fun _ : Finset (Fin s) => True)
  obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp (h ⟨a,trivial⟩)
  simp at e
  subst x
  exact hx

/-- Test all pairs of strictly lower-degree polynomial words. -/
def passes (u : Word s) : Bool :=
  (masks s).all fun a => (masks s).all fun b => !(matchesProduct u a b)

private theorem positive {p : Bit[X]} (h : p ≠ 0) (hu : ¬ IsUnit p) :
    0 < p.natDegree := by
  by_contra! hz
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
  have h0 : p.coeff 0 ≠ 0 := by intro h0; exact h (he.trans (by rw [h0,map_zero]))
  exact hu (he.symm ▸ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0)) : IsUnit p)

theorem passes_iff (hs : 0 < s) (u : Word s) :
    passes u = true ↔ Irreducible (candidate u) := by
  have hu := degree u
  have hn := (monic u).ne_zero
  simp only [passes,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    matchesProduct_eq hs]
  constructor
  · intro h
    refine irreducible_iff.mpr ⟨fun e => by have := natDegree_eq_zero_of_isUnit e; omega,?_⟩
    intro a b he
    have ha : a ≠ 0 := by intro e; simp [e] at he; contradiction
    have hb : b ≠ 0 := by intro e; simp [e] at he; contradiction
    rw [he,natDegree_mul ha hb] at hu
    by_contra! hf
    have h1 := positive ha hf.1
    have h2 := positive hb hf.2
    exact h (pack s a) (masks_complete _) (pack s b) (masks_complete _)
      (by rw [decode_pack (by omega : a.natDegree < s),decode_pack (by omega : b.natDegree < s),he])
  · intro h a _ b _ he
    have ha := decode_lt hs a
    have hb := decode_lt hs b
    have ht := (natDegree_mul_le (p := decode a) (q := decode b))
    rw [← he] at ht
    rcases (irreducible_iff.mp h).2 he with e|e <;>
      have := natDegree_eq_zero_of_isUnit e <;> omega

theorem exists_candidate (hs : 0 < s) : ∃ u : Word s, passes u = true := by
  letI : NeZero s := ⟨hs.ne'⟩
  obtain ⟨x,hx⟩ := Field.exists_primitive_element_of_finite_top Bit (GaloisField 2 s)
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq Bit x).mp hx
  have hd' : (minpoly Bit x).natDegree = s := hd.trans (GaloisField.finrank 2 hs.ne')
  have hi := IsIntegral.of_finite Bit x
  refine ⟨pack s (minpoly Bit x), (passes_iff hs _).mpr ?_⟩
  rw [pack_monic (minpoly.monic hi) hd']
  exact minpoly.irreducible hi

def search (s : ℕ) := (masks s).find? passes

theorem search_success (hs : 0 < s) :
    ∃ u, search s = some u ∧ Irreducible (candidate u) := by
  obtain ⟨v,hv⟩ := exists_candidate hs
  have h : (search s).isSome = true := List.find?_isSome.mpr ⟨v,masks_complete _,hv⟩
  cases he : search s with
  | none => simp [he] at h
  | some u => exact ⟨u,rfl,(passes_iff hs u).mp (List.find?_some he)⟩

def modulus (s : ℕ) := (search s).getD ∅

theorem modulus_irreducible (hs : 0 < s) : Irreducible (candidate (modulus s)) := by
  obtain ⟨u,h,hu⟩ := search_success hs
  unfold modulus
  rw [h]
  exact hu

end QLDPCEncoding.AdditiveFFT.BinaryField
