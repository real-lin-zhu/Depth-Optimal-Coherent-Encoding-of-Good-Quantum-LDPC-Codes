import QLDPCEncoding.TailEvaluation
import Mathlib.Tactic.Ring

namespace QLDPCEncoding.AdditiveFFT
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

private theorem twice (x : K) : x+x = 0 := by
  rw [← two_mul, show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2, zero_mul]

/-- Basis vectors in descending order. The tail spans the smaller subspace. -/
def vanish : List K → K → K
  | [], x => x
  | b::l, x => vanish l x ^ 2 + vanish l b * vanish l x

theorem additive (l : List K) (x y : K) :
    vanish l (x+y) = vanish l x + vanish l y := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [vanish,ih,add_sq,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2]
    ring

def Good : List K → Prop
  | [] => True
  | b::l => vanish l b ≠ 0 ∧ Good l

def Path : List K → Type
  | [] => Unit
  | _::l => Bool × Path l

def offset : (l : List K) → Path l → K
  | [], _ => 0
  | b::l, p => (if p.1 then b else 0) + offset l p.2

theorem zeroOn (l : List K) (p : Path l) : vanish l (offset l p) = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change Bool × Path l at p
    obtain ⟨t,p⟩ := p
    cases t
    · simp [offset,vanish,ih]
    · simp only [offset,if_true,vanish,additive,ih,add_zero,pow_two,twice]

def factor (l : List K) (b x : K) := vanish l x / vanish l b

theorem onCoset (l : List K) (b a : K) (h : vanish l b ≠ 0) (t : Bool) (p : Path l) :
    factor l b (a + offset (b::l) (t,p)) = factor l b a + if t then 1 else 0 := by
  cases t
  · simp [factor,offset,additive,zeroOn]
  · simp [factor,offset,additive,zeroOn,add_div,h]

/-- Interpret coefficients in the product basis of (E.4). -/
def value : (l : List K) → (Path l → K) → K → K
  | [], f, _ => f ()
  | b::l, f, x => value l (fun p => f (false,p)) x +
      factor l b x * value l (fun p => f (true,p)) x

omit [CharP K 2] in
theorem combine (l : List K) (f g : Path l → K) (c x : K) :
    value l (fun p => f p + c * g p) x = value l f x + c * value l g x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [value]
    rw [ih (fun p => f (false,p)) (fun p => g (false,p)),
        ih (fun p => f (true,p)) (fun p => g (true,p))]
    ring

def butterfly (c x y : K) (t : Bool) : K :=
  let u := x + c*y
  if t then y + u else u

theorem undo (c x y : K) :
    let u := butterfly c x y false
    let v := butterfly c x y true
    (u + c*(v+u),v+u) = (x,y) := by
  simp [butterfly,add_assoc,twice]

def transform : (l : List K) → K → (Path l → K) → Path l → K
  | [], _, f, p => f p
  | b::l, a, f, p =>
    transform l (a + if p.1 then b else 0)
      (fun q => butterfly (factor l b a) (f (false,q)) (f (true,q)) p.1) p.2

theorem correct (l : List K) (h : Good l) (a : K) (f : Path l → K) (p : Path l) :
    transform l a f p = value l f (a + offset l p) := by
  induction l generalizing a with
  | nil => cases p; rfl
  | cons b l ih =>
    change Bool × Path l at p
    obtain ⟨t,p⟩ := p
    have hc := onCoset l b a h.1 t p
    have he (x y : K) : butterfly (factor l b a) x y t =
        x + (factor l b a + if t then 1 else 0)*y := by
      cases t <;> simp [butterfly]
      ring
    simp only [transform]
    rw [ih h.2,value,hc]
    simp only [he,offset,add_assoc]
    exact combine l (fun q => f (false,q)) (fun q => f (true,q)) _ _

def inverse : (l : List K) → K → (Path l → K) → Path l → K
  | [], _, f, p => f p
  | b::l, a, f, p =>
    let u := inverse l (a+0) (fun q => f (false,q)) p.2
    let v := inverse l (a+b) (fun q => f (true,q)) p.2
    if p.1 then v+u else u + factor l b a * (v+u)

theorem reversible (l : List K) (a : K) (f : Path l → K) :
    inverse l a (transform l a f) = f := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    funext p
    change Bool × Path l at p
    obtain ⟨t,p⟩ := p
    cases t <;> simp only [inverse,transform,Bool.false_eq_true,if_false,if_true,ih]
    · exact congrArg Prod.fst (undo _ _ _)
    · exact congrArg Prod.snd (undo _ _ _)

def subspace : List K → K[X]
  | [] => X
  | b::l => subspace l ^ 2 + C (vanish l b) * subspace l

omit [CharP K 2] in
theorem subspaceEval (l : List K) (x : K) : (subspace l).eval x = vanish l x := by
  induction l with
  | nil => simp [subspace,vanish]
  | cons b l ih => simp [subspace,vanish,ih]

omit [CharP K 2] in
theorem subspaceDegree (l : List K) : (subspace l).natDegree = 2 ^ l.length := by
  induction l with
  | nil => simp [subspace]
  | cons b l ih =>
    rw [subspace,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow,ih,List.length_cons,pow_succ']
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [natDegree_pow,ih]
    have : 0 < 2 ^ l.length := by positivity
    omega

def rank : (l : List K) → Path l → ℕ
  | [], _ => 0
  | _::l, p => (if p.1 then 2 ^ l.length else 0) + rank l p.2

omit [CharP K 2] in
/-- Polynomial division at each node converts the ordinary basis to the
FFT basis. Every coefficient at a rank above the degree is zero. -/
theorem represent (l : List K) (h : Good l) (P : K[X]) (hp : P.natDegree < 2 ^ l.length) :
    ∃ f : Path l → K, (∀ x, value l f x = P.eval x) ∧
      ∀ p, P.natDegree < rank l p → f p = 0 := by
  induction l generalizing P with
  | nil =>
    have he : P.natDegree = 0 := by simpa using hp
    refine ⟨fun _ => P.coeff 0,fun x => ?_,fun p h => (Nat.not_lt_zero _ h).elim⟩
    conv => rhs; rw [eq_C_of_natDegree_eq_zero he,eval_C]
    rfl
  | cons b l ih =>
    let B := C (vanish l b)⁻¹ * subspace l
    have hb : B.natDegree = 2 ^ l.length := by
      exact (natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero h.1)) _).trans
        (subspaceDegree l)
    have hn : B.natDegree ≠ 0 := by rw [hb]; positivity
    have hB : B ≠ 0 := fun e => hn (by rw [e,natDegree_zero])
    have hm := Polynomial.natDegree_mod_lt P hn
    have hd := EuclideanDomain.mod_add_div P B
    have he : B * (P / B) = P - P % B := by
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hd)
    have hq : P / B ≠ 0 → B.natDegree + (P / B).natDegree ≤ P.natDegree := by
      intro hn'
      have hw := natDegree_sub_le P (P % B)
      rw [← he,natDegree_mul hB hn'] at hw
      omega
    rw [List.length_cons,pow_succ] at hp
    obtain ⟨u,hu,zu⟩ := ih h.2 (P % B) (by omega)
    by_cases hz : P / B = 0
    · rw [hz,mul_zero,add_zero] at hd
      refine ⟨fun p => if p.1 then 0 else u p.2,?_,?_⟩
      · intro x
        have zero (k : List K) : value k (fun _ => 0) x = 0 := by
          induction k with
          | nil => rfl
          | cons c k ihk => simp [value,ihk]
        simp only [value,Bool.false_eq_true,if_false,if_true,zero,mul_zero,add_zero,hu,hd]
      · rintro ⟨t,p⟩ ht
        cases t
        · apply zu
          simpa [rank,hd] using ht
        · rfl
    · have hh := hq hz
      obtain ⟨v,hv,zv⟩ := ih h.2 (P / B) (by omega)
      refine ⟨fun p => if p.1 then v p.2 else u p.2,?_,?_⟩
      · intro x
        have hx := congrArg (Polynomial.eval x) hd
        simp only [eval_add,eval_mul,B,eval_C,subspaceEval] at hx
        simp only [value,Bool.false_eq_true,if_false,if_true,hu,hv,factor,div_eq_mul_inv]
        simpa only [mul_comm (vanish l b)⁻¹] using hx
      · rintro ⟨t,p⟩ ht
        cases t <;> simp only [rank,Bool.false_eq_true,if_false,if_true,zero_add] at ht ⊢
        · exact zu p (by omega)
        · exact zv p (by omega)

theorem offsetInjective (l : List K) (h : Good l) : Function.Injective (offset l) := by
  induction l with
  | nil => rintro ⟨⟩ ⟨⟩ _; rfl
  | cons b l ih =>
    rintro ⟨t,p⟩ ⟨u,q⟩ e
    have he := congrArg (vanish l) e
    cases t <;> cases u <;> simp only [offset,Bool.false_eq_true,if_true,if_false,zero_add,
      additive,zeroOn,add_zero,add_right_inj] at e he
    · rw [ih h.2 e]
    · exact (h.1 he.symm).elim
    · exact (h.1 he).elim
    · rw [ih h.2 e]

omit [Field K] [CharP K 2] in
theorem pathCard (l : List K) : Nat.card (Path l) = 2 ^ l.length := by
  induction l with
  | nil => simp [Path]
  | cons b l ih =>
    change Nat.card (Bool × Path l) = _
    rw [Nat.card_prod,ih,List.length_cons,pow_succ']
    simp

section Coordinates
variable {I : Type} [DecidableEq I] [Algebra Bit K] (e : K ≃ₗ[Bit] Bits I)

def basisList (xs : List I) := xs.map fun i => e.symm (Pi.single i 1)

theorem vanish_off (xs : List I) (x : K) (hz : vanish (basisList e xs) x = 0)
    (i : I) (hi : i ∉ xs) : e x i = 0 := by
  induction xs generalizing x with
  | nil =>
    change x = 0 at hz
    simp [hz]
  | cons j js ih =>
    let b := e.symm (Pi.single j 1)
    have ht : i ∉ js := fun h => hi (List.mem_cons_of_mem _ h)
    have hne : i ≠ j := fun he => hi (List.mem_cons.mpr (.inl he))
    change vanish (b :: basisList e js) x = 0 at hz
    rw [vanish,pow_two,← add_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · rw [← additive] at h
      simpa [b,Pi.single_eq_of_ne hne] using ih (x+b) h ht
    · exact ih x h ht

theorem basisList_good (xs : List I) (hn : xs.Nodup) : Good (basisList e xs) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨hi,hxs⟩ := List.nodup_cons.mp hn
    refine ⟨?_,ih hxs⟩
    intro hz
    have h := vanish_off e xs (e.symm (Pi.single i 1)) hz i hi
    simp at h

end Coordinates

theorem fieldTable [Fintype K] {n : ℕ} (hc : Fintype.card K = 2 ^ n)
    (l : List K) (hl : l.length = n) (hg : Good l) :
    ∃ e : Path l ≃ K,
      ∀ P : K[X], P.natDegree < 2 ^ n →
        ∃ f : Path l → K, (∀ p, P.natDegree < rank l p → f p = 0) ∧
          (∀ p, transform l 0 f p = P.eval (e p)) ∧ inverse l 0 (transform l 0 f) = f := by
  have hb : Function.Bijective (offset l) := by
    have hcard : Nat.card (Path l) = Nat.card K := by
      rw [pathCard,hl,Nat.card_eq_fintype_card,hc]
    exact (Nat.bijective_iff_injective_and_card (offset l)).mpr ⟨offsetInjective l hg,hcard⟩
  refine ⟨Equiv.ofBijective _ hb,fun P hp => ?_⟩
  obtain ⟨f,hf,hz⟩ := represent l hg P (by rwa [hl])
  refine ⟨f,hz,fun p => ?_,reversible _ _ _⟩
  rw [correct _ hg,zero_add,hf]
  rfl

end
end QLDPCEncoding.AdditiveFFT
