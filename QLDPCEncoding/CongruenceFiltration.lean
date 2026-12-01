import QLDPCEncoding.CongruenceReduction
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Multiplication in the congruence filtration

The subgroup indexed by `s` has entries congruent to the identity
modulo `2^(s+1)`. In particular its first term is the entire seed.
-/

namespace QLDPCEncoding.CongruenceSeed

open Matrix
open scoped commutatorElement

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℕ}

/-- The scalar for the subgroup at index `s`. -/
def filtrationScalar (t s : ℕ) : Coeff t := ((2 ^ (s + 1) : ℕ) : Coeff t)

/-- The principal congruence filtration inside the seed, indexed
from zero and extended by the identity at the end. -/
def filtration (I : Type*) [Fintype I] [DecidableEq I] (t s : ℕ) : Subgroup (Group I t) :=
  if h : s ≤ t then (reduceGroup (I := I) s t h).ker else ⊥

theorem filtration_eq_ker {s : ℕ} (h : s ≤ t) :
    filtration I t s = (reduceGroup (I := I) s t h).ker :=
  dif_pos h

theorem mem_filtration_iff (s : ℕ) (g : Group I t) :
    g ∈ filtration I t s ↔ ∃ X : Matrix I I (Coeff t), g.1.1 = 1 + filtrationScalar t s • X := by
  by_cases h : s ≤ t
  · rw [filtration, dif_pos h]
    let r := reduceLevel s t h
    constructor
    · intro hmem
      have hred : r.mapMatrix g.1.1 = 1 :=
        congrArg (fun g' : Group I s => g'.1.1) hmem
      have hz : r.mapMatrix (g.1.1 - 1) = 0 := by rw [map_sub, hred, map_one, sub_self]
      have he (i j : I) : ∃ u : Coeff t, (g.1.1 - 1) i j = filtrationScalar t s * u :=
        (reduceLevel_eq_zero_iff s t h _).mp (congr_fun (congr_fun hz i) j)
      choose x hx using he
      have hX : g.1.1 - 1 = filtrationScalar t s • Matrix.of x := Matrix.ext hx
      exact ⟨Matrix.of x, (sub_eq_iff_eq_add.mp hX).trans (add_comm _ _)⟩
    · rintro ⟨X, hg⟩
      apply Subtype.ext
      apply Subtype.ext
      change r.mapMatrix g.1.1 = 1
      rw [hg, map_add, map_one]
      refine add_eq_left.mpr (Matrix.ext fun i j => ?_)
      change r (filtrationScalar t s * X i j) = 0
      exact (reduceLevel_eq_zero_iff s t h _).mpr ⟨X i j, rfl⟩
  · have hzero : filtrationScalar t s = 0 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact pow_dvd_pow _ (by omega)
    simp only [filtration, dif_neg h, Subgroup.mem_bot, hzero, zero_smul, add_zero]
    exact ⟨fun hg => ⟨0, congrArg (fun g' : Group I t => g'.1.1) hg⟩,
      fun ⟨_, hg⟩ => Subtype.ext (Subtype.ext hg)⟩

theorem filtration_antitone : Antitone (filtration I t) := by
  intro s u h g hg
  obtain ⟨X, hX⟩ := (mem_filtration_iff u g).mp hg
  have hscale : filtrationScalar t u = filtrationScalar t s * ((2 ^ (u - s) : ℕ) : Coeff t) := by
    unfold filtrationScalar
    rw [← Nat.cast_mul, ← pow_add]
    exact congrArg (fun e : ℕ => ((2 ^ e : ℕ) : Coeff t)) (by omega)
  exact (mem_filtration_iff s g).mpr ⟨((2 ^ (u - s) : ℕ) : Coeff t) • X, by
    rw [smul_smul, ← hscale, hX]⟩

@[simp] theorem filtration_zero : filtration I t 0 = ⊤ := by
  apply top_unique
  intro g _
  rw [filtration, dif_pos (Nat.zero_le t)]
  apply Subtype.ext
  apply Subtype.ext
  change (reduceLevel 0 t (Nat.zero_le t)).mapMatrix g.1.1 = 1
  exact (mem_seed_iff g.1).mp g.2

@[simp] theorem filtration_last : filtration I t t = ⊥ := by
  ext g
  simp only [filtration, dif_pos le_rfl, MonoidHom.mem_ker, Subgroup.mem_bot]
  have h : reduceGroup t t le_rfl g = g :=
    Subtype.ext (Subtype.ext (Matrix.ext fun i j => reduceLevel_self t (g.1.1 i j)))
  rw [h]

theorem card_filtration_fin_succ (N t s : ℕ) (h : s ≤ t) :
    Nat.card (filtration (Fin (N + 1)) t s) = 2 ^ (((N + 1) ^ 2 - 1) * (t - s)) := by
  rw [filtration, dif_pos h]
  exact card_reduceGroup_ker N s t h

/-- The exact square of a matrix in the congruence filtration. -/
theorem square_one_add_filtration (s : ℕ) (X : Matrix I I (Coeff t)) :
    (1 + filtrationScalar t s • X) ^ 2 =
      1 + filtrationScalar t (s + 1) • (X + ((2 ^ s : ℕ) : Coeff t) • (X * X)) := by
  let a := filtrationScalar t s
  let b := filtrationScalar t (s + 1)
  have hadd : a + a = b := by
    change (((2 ^ (s + 1) : ℕ) : Coeff t)) + ((2 ^ (s + 1) : ℕ) : Coeff t) =
      ((2 ^ (s + 1 + 1) : ℕ) : Coeff t)
    rw [← Nat.cast_add, ← Nat.mul_two, ← pow_succ (2 : ℕ) (s + 1)]
  have hmul : a * a = b * ((2 ^ s : ℕ) : Coeff t) := by
    change (((2 ^ (s + 1) : ℕ) : Coeff t)) * ((2 ^ (s + 1) : ℕ) : Coeff t) =
      ((2 ^ (s + 1 + 1) : ℕ) : Coeff t) * ((2 ^ s : ℕ) : Coeff t)
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add]
    exact congrArg (fun e : ℕ => ((2 ^ e : ℕ) : Coeff t)) (by omega)
  change (1 + a • X) ^ 2 = 1 + b • (X + ((2 ^ s : ℕ) : Coeff t) • (X * X))
  calc
    _ = 1 + (a + a) • X + (a * a) • (X * X) := by
      simp only [pow_two (1 + a • X), Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, add_smul]
      abel
    _ = _ := by rw [hadd, hmul, smul_add, smul_smul, add_assoc]

theorem square_mem_filtration (s : ℕ) {g : Group I t} (hg : g ∈ filtration I t s) :
    g ^ 2 ∈ filtration I t (s + 1) := by
  obtain ⟨X, hX⟩ := (mem_filtration_iff s g).mp hg
  refine (mem_filtration_iff (s + 1) _).mpr ⟨X + ((2 ^ s : ℕ) : Coeff t) • (X * X), ?_⟩
  change g.1.1 ^ 2 = _
  rw [hX, square_one_add_filtration]

theorem commutator_mem_filtration (s u : ℕ) {g k : Group I t}
    (hg : g ∈ filtration I t s) (hk : k ∈ filtration I t u) :
    ⁅g, k⁆ ∈ filtration I t (s + u + 1) := by
  obtain ⟨X, hX⟩ := (mem_filtration_iff s g).mp hg
  obtain ⟨Y, hY⟩ := (mem_filtration_iff u k).mp hk
  let a := filtrationScalar t s
  let b := filtrationScalar t u
  let c := filtrationScalar t (s + u + 1)
  have hscale : a * b = c := by
    change (((2 ^ (s + 1) : ℕ) : Coeff t)) * ((2 ^ (u + 1) : ℕ) : Coeff t) =
      ((2 ^ (s + u + 1 + 1) : ℕ) : Coeff t)
    rw [← Nat.cast_mul, ← pow_add]
    exact congrArg (fun e : ℕ => ((2 ^ e : ℕ) : Coeff t)) (by omega)
  have hswap : b * a = a * b := mul_comm _ _
  have hdiff : g.1.1 * k.1.1 - k.1.1 * g.1.1 = c • (X * Y - Y * X) := by
    rw [hX, hY]
    change (1 + a • X) * (1 + b • Y) - (1 + b • Y) * (1 + a • X) = c • (X * Y - Y * X)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, hswap, hscale, smul_sub]
    abel
  let G := (g⁻¹).1.1
  let K := (k⁻¹).1.1
  have hcancel : k.1.1 * g.1.1 * G * K = 1 := by
    change (k * g * g⁻¹ * k⁻¹).1.1 = (1 : Group I t).1.1
    rw [mul_inv_cancel_right, mul_inv_cancel]
  refine (mem_filtration_iff (s + u + 1) _).mpr ⟨(X * Y - Y * X) * G * K, ?_⟩
  change g.1.1 * k.1.1 * G * K = 1 + c • ((X * Y - Y * X) * G * K)
  have hc : g.1.1 * k.1.1 * G * K - 1 = c • ((X * Y - Y * X) * G * K) := by
    rw [← hcancel, ← Matrix.sub_mul, ← Matrix.sub_mul, hdiff, Matrix.smul_mul, Matrix.smul_mul]
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

theorem commutator_filtration_le (s u : ℕ) :
    ⁅filtration I t s, filtration I t u⁆ ≤ filtration I t (s + u + 1) :=
  Subgroup.commutator_le.mpr fun _ hg _ hk => commutator_mem_filtration s u hg hk

end QLDPCEncoding.CongruenceSeed
