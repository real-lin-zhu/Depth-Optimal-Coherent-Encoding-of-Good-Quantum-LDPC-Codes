import QLDPCEncoding.SeedPeriod
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace QLDPCEncoding.FreeSeed
open scoped Pointwise
noncomputable section

abbrev Word := FreeMonoid Bool
abbrev Poly := MonoidAlgebra Bit Word
abbrev Index := Fin 3
abbrev Mat := Matrix Index Index Poly

def vanishes (s : ℕ) (p : Poly) := ∀ w ∈ p.coeff.support, s ≤ w.length

theorem product {s t : ℕ} {p q : Poly} (hp : vanishes s p) (hq : vanishes t q) :
    vanishes (s+t) (p*q) := by
  classical
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset p q hw)
  rw [FreeMonoid.length_mul]
  exact Nat.add_le_add (hp a ha) (hq b hb)

def trunc (s : ℕ) : Ideal Poly where
  carrier := {p | vanishes s p}
  zero_mem' := by intro w hw; simp at hw
  add_mem' := by
    intro p q hp hq w hw
    by_contra! h
    have e (u : Poly) (hu : vanishes s u) : u.coeff w = 0 :=
      not_ne_iff.mp (fun hn => (hu w (Finsupp.mem_support_iff.mpr hn)).not_gt h)
    exact (Finsupp.mem_support_iff.mp hw) (by simp [e p hp,e q hq])
  smul_mem' := by
    intro p q hq
    exact (Nat.zero_add s) ▸ product (p := p) (s := 0) (fun _ _ => Nat.zero_le _) hq

instance (s : ℕ) : (trunc s).IsTwoSided where
  mul_mem_of_left _q hp := product hp (t := 0) (fun _ _ => Nat.zero_le _)

def J (s : ℕ) : Ideal Mat := (trunc s).matrix Index

instance (s : ℕ) : (J s).IsTwoSided where
  mul_mem_of_left B hA := by
    intro i j
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun k _ => (trunc s).mul_mem_right _ (hA i k)

abbrev RingAt (s : ℕ) := Mat ⧸ J s
abbrev proj (s : ℕ) := Ideal.Quotient.mk (J s)

instance finiteRing (s : ℕ) : Finite (RingAt s) := by
  classical
  let W := {w : Word // w.length < s}
  let : Finite W := List.finite_length_lt Bool s
  let read : Mat → Index → Index → W → Bit := fun M i j w => (M i j).coeff w
  let rep := Function.surjInv (Ideal.Quotient.mk_surjective (I := J s))
  have he := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := J s))
  apply Finite.of_injective (read ∘ rep)
  intro x y h
  suffices proj s (rep x) = proj s (rep y) by exact (he x).symm.trans (this.trans (he y))
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  intro i j w hw
  by_contra! hlt
  have hv : (rep x i j).coeff w = (rep y i j).coeff w :=
    congrFun (congrFun (congrFun h i) j) ⟨w,hlt⟩
  exact (Finsupp.mem_support_iff.mp hw) (by simp [hv])

theorem Jmul {s t : ℕ} {M N : Mat} (hm : M ∈ J s) (hn : N ∈ J t) : M*N ∈ J (s+t) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => product (hm i k) (hn k j)

def elementary (i j : Index) (h : i ≠ j) (a : Poly) : Matˣ :=
  let M : Mat := 1 + Matrix.single i j a
  have he : M * M = 1 := by
    unfold M
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h.symm _,
      add_zero, add_assoc, binary_add_self, add_zero]
  ⟨M,M,he,he⟩

def EL : Subgroup Matˣ :=
  Subgroup.closure {M | ∃ (i j : Index) (h : i ≠ j) (a : Poly), M = elementary i j h a}

def Γ : Subgroup Matˣ := EL ⊓ (Units.map (proj 1).toMonoidHom).ker

def seed (s : ℕ) : Subgroup (RingAt s)ˣ := Γ.map (Units.map (proj s).toMonoidHom)

instance seedFintype (s : ℕ) : Fintype (seed s) := Fintype.ofFinite _

def imageIdeal (s t : ℕ) : Ideal (RingAt s) where
  carrier := {y | ∃ x ∈ J t, proj s x = y}
  zero_mem' := ⟨0,(J t).zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(J t).add_mem hx hy,map_add _ _ _⟩
  smul_mem' := by
    rintro b _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := (show Function.Surjective (proj s) from Ideal.Quotient.mk_surjective) b
    exact ⟨_,(J t).mul_mem_left a hx,map_mul _ _ _⟩

instance (s t : ℕ) : (imageIdeal s t).IsTwoSided where
  mul_mem_of_left := by
    rintro _ b ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := (show Function.Surjective (proj s) from Ideal.Quotient.mk_surjective) b
    exact ⟨_,(J t).mul_mem_right a hx,map_mul _ _ _⟩

theorem killed (s : ℕ) : imageIdeal s 1 ^ s = ⊥ := by
  have step (t : ℕ) : imageIdeal s 1 ^ t ≤ imageIdeal s t := by
    induction t with
    | zero =>
      intro x _
      obtain ⟨a,rfl⟩ := (show Function.Surjective (proj s) from Ideal.Quotient.mk_surjective) x
      exact ⟨a,fun _ _ _ _ => Nat.zero_le _,rfl⟩
    | succ t ih =>
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      apply Ideal.mul_le.mpr
      rintro a ha _ ⟨b,hb,rfl⟩
      obtain ⟨c,hc,rfl⟩ := ih ha
      exact ⟨_,Jmul hc hb,map_mul _ _ _⟩
  apply eq_bot_iff.mpr
  refine (step s).trans ?_
  rintro _ ⟨x,hx,rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

def rep (s : ℕ) : seed s →* RingAt s := (Units.coeHom _).comp (seed s).subtype

theorem faithful (s : ℕ) : Function.Injective (rep s) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem congruent (s : ℕ) (x : seed s) : rep s x - 1 ∈ imageIdeal s 1 := by
  obtain ⟨x, a, ha, rfl⟩ := x
  have he : proj 1 a.val = 1 := congrArg Units.val (show Units.map (proj 1).toMonoidHom a = 1 from ha.2)
  have hh : a.val - 1 ∈ J 1 := Ideal.Quotient.eq_zero_iff_mem.mp
    (show proj 1 (a.val - 1) = 0 by rw [map_sub, map_one, he, sub_self])
  exact ⟨_,hh,show proj s (a.val - 1) = proj s a.val - 1 by rw [map_sub,map_one]⟩

theorem twoGroup (s : ℕ) : IsPGroup 2 (seed s) := by
  intro x
  let u := rep s x - 1
  have hu : u ^ s = 0 := by
    have h := Ideal.pow_mem_pow (congruent s x) s
    rw [killed] at h
    exact h
  refine ⟨s, faithful s ?_⟩
  rw [map_pow,map_one, show rep s x = 1 + u by unfold u; abel,
    add_pow_dyadic binary_add_self (Commute.one_left _), one_pow,
    pow_eq_zero_of_le (Nat.lt_two_pow_self (n := s)).le hu, add_zero]

theorem period (s : ℕ) :
    ∃ j : ℕ, 2 ^ j ≤ 2 * ((s-1) * Nat.log 2 (Fintype.card (seed s)) + 1) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (U : Matrix I I (MonoidAlgebra Bit (seed s))),
        U.map (augmentation (E := seed s)) = 1 → U ^ (2 ^ j : ℕ) = 1 :=
  SeedPeriod.dyadicPeriod (twoGroup s) s
    (SeedPeriod.cutoffOfRepresentation (rep s) (faithful s) _ s (killed s) (congruent s))

/-- An independent coefficient for every nonempty word of length below s. -/
abbrev Labels (s : ℕ) := Σ i : Fin (s-1), Fin (i.val+1) → Bool

def label (s : ℕ) : Labels s ↪ Word where
  toFun t := FreeMonoid.ofList (List.ofFn t.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have h : List.ofFn x = List.ofFn y := FreeMonoid.ofList.injective he
    have hij : i = j := by
      have := congrArg List.length h
      simp only [List.length_ofFn] at this
      exact Fin.ext (Nat.succ.inj this)
    subst j
    rw [List.ofFn_injective h]

def polynomial (s : ℕ) (b : Bits (Labels s)) : Poly :=
  MonoidAlgebra.ofCoeff ((Finsupp.equivFunOnFinite.symm b).embDomain (label s))

theorem constantZero (s : ℕ) (b : Bits (Labels s)) : polynomial s b ∈ trunc 1 := by
  intro w hw
  simp only [polynomial, MonoidAlgebra.coeff_ofCoeff, Finsupp.support_embDomain,
    Finset.mem_map] at hw
  obtain ⟨i,_,rfl⟩ := hw
  simp [label,FreeMonoid.length]

def unipotent (s : ℕ) (b : Bits (Labels s)) : seed s := by
  let a := polynomial s b
  let e := elementary 0 1 (by decide) a
  have h : e ∈ Γ := by
    constructor
    · exact Subgroup.subset_closure ⟨0,1,by decide,a,rfl⟩
    · apply MonoidHom.mem_ker.mpr
      apply Units.ext
      change proj 1 (1 + Matrix.single 0 1 a) = 1
      rw [map_add,map_one,add_eq_left]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro i j
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 1
        · subst j; rw [Matrix.single_apply_same]; exact constantZero _ _
        · rw [Matrix.single_apply, if_neg (by simp [Ne.symm hj])]
          exact (trunc 1).zero_mem
      · rw [Matrix.single_apply, if_neg (by simp [Ne.symm hi])]
        exact (trunc 1).zero_mem
  exact ⟨_,e,h,rfl⟩

theorem independent (s : ℕ) : Function.Injective (unipotent s) := by
  intro b c h
  have he := congrArg (rep s) h
  change proj s (1 + Matrix.single 0 1 (polynomial s b)) =
    proj s (1 + Matrix.single 0 1 (polynomial s c)) at he
  have hh := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he
  rw [add_sub_add_left_eq_sub] at hh
  have hm : polynomial s b - polynomial s c ∈ trunc s := by
    simpa using hh 0 1
  funext i
  have hi : (label s i).length < s := by
    change (List.ofFn i.2).length < s
    rw [List.length_ofFn]
    have := i.1.isLt
    omega
  have hz : (polynomial s b - polynomial s c).coeff (label s i) = 0 :=
    not_ne_iff.mp (fun hn => hi.not_ge (hm _ (Finsupp.mem_support_iff.mpr hn)))
  simpa [polynomial, sub_eq_zero] using hz

theorem size (s : ℕ) (hs : 1 ≤ s) : 2 ^ s - 2 ≤ Nat.log 2 (Fintype.card (seed s)) := by
  have count (n : ℕ) : (∑ i : Fin n, (2 : ℕ) ^ (i.val+1)) + 2 = 2 ^ (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      rw [pow_succ 2 (n+1)]
      omega
  have hc : Fintype.card (Labels s) + 2 = 2 ^ s := by
    simp only [Labels,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      count,Nat.sub_add_cancel hs]
  have h := Fintype.card_le_of_injective _ (independent s)
  rw [Fintype.card_fun, show Fintype.card Bit = 2 by decide] at h
  rw [show 2 ^ s - 2 = Fintype.card (Labels s) by omega]
  exact Nat.le_log_of_pow_le (by decide) h

end
end QLDPCEncoding.FreeSeed
