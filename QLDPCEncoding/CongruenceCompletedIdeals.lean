import QLDPCEncoding.CongruenceCompletedLeading
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Finite generation of left ideals in the completed algebra

The first exponents of a left ideal form an additive semigroup ideal.
Dickson's lemma selects finitely many exponents. Successive cancellations
by their chosen lifts stabilize in each finite quotient and therefore
give an exact expression with those generators.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

private def firstExponentIdeal {N : ℕ} (I : Ideal (LevelFourCompletion N)) :
    AddSemigroupIdeal (LevelFourExponent N) where
  carrier := {e | ∃ (x : LevelFourCompletion N) (hx : x ≠ 0),
    x ∈ I ∧ completedLevelFourFirstExponent x hx = e}
  vadd_mem' f := by
    rintro e ⟨x, hx, hxI, rfl⟩
    let m := completedLevelFourMonomial N f
    obtain ⟨hn, he⟩ := completedLevelFourFirstExponent_mul (completedLevelFourMonomial_ne_zero f) hx
    refine ⟨m * x, hn, I.mul_mem_left m hxI, ?_⟩
    rw [he, completedLevelFourFirstExponent_monomial]
    rfl

private theorem exists_eventually_first_degree_gt {N : ℕ} (r : ℕ → LevelFourCompletion N)
    (hzero : ∀ n, r n = 0 → r (n + 1) = 0)
    (hlt : ∀ n (hn : r n ≠ 0) (hm : r (n + 1) ≠ 0),
      toDegLex (completedLevelFourFirstExponent (r n) hn) <
        toDegLex (completedLevelFourFirstExponent (r (n + 1)) hm))
    (d : ℕ) : ∃ k, ∀ n ≥ k, ∀ hn : r n ≠ 0, d < (completedLevelFourFirstExponent (r n) hn).degree := by
  classical
  by_cases h : ∃ k, r k = 0
  · obtain ⟨k, hk⟩ := h
    have hrzero {n : ℕ} (hn : k ≤ n) : r n = 0 := by
      induction n, hn using Nat.le_induction with
      | base => exact hk
      | succ m _ ih => exact hzero m ih
    exact ⟨k, fun _ hn hnz => (hnz (hrzero hn)).elim⟩
  · have hnz (n) : r n ≠ 0 := fun hn => h ⟨n, hn⟩
    let e (n : ℕ) := completedLevelFourFirstExponent (r n) (hnz n)
    have hm : StrictMono (fun n => toDegLex (e n)) :=
      strictMono_nat_of_lt_succ fun n => hlt n (hnz n) (hnz (n + 1))
    have hlarge : ∃ n, d < (e n).degree := by
      by_contra! hd
      let bounded (n : ℕ) : LevelFourIndex (Fin (N + 1)) → Fin (d + 1) := fun i =>
        ⟨e n i, Nat.lt_succ_of_le ((levelFourExponent_le_degree (e n) i).trans (hd n))⟩
      have hbounded : Function.Injective bounded := by
        intro m n he
        apply hm.injective
        apply congrArg toDegLex
        ext i
        exact congrArg Fin.val (congrFun he i)
      exact (Finite.of_injective bounded hbounded).false
    obtain ⟨k, hk⟩ := hlarge
    exact ⟨k, fun n hkn _ => hk.trans_le (Finsupp.DegLex.monotone_degree (hm.monotone hkn))⟩

private theorem firstExponent_congr {N : ℕ} {x y : LevelFourCompletion N} (h : x = y)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    completedLevelFourFirstExponent x hx = completedLevelFourFirstExponent y hy := by
  subst y
  rfl

set_option maxHeartbeats 1500000 in
/-- Every left ideal of the completed congruence algebra is finitely generated. -/
theorem completedLevelFour_ideal_fg (N : ℕ) (I : Ideal (LevelFourCompletion N)) : I.FG := by
  classical
  let R := LevelFourCompletion N
  let proj := levelFourAlgebraProject (Fin (N + 1))
  let E := firstExponentIdeal I
  obtain ⟨exponents, hexponents⟩ :=
    AddSemigroupIdeal.fg_iff.mp (AddSemigroupIdeal.fg_of_wellQuasiOrderedLE E)
  let Index := ↥exponents
  have hexp (j : Index) : ∃ (g : R) (hg : g ≠ 0),
      g ∈ I ∧ completedLevelFourFirstExponent g hg = j.val := by
    have hj : j.val ∈ E := by
      rw [hexponents]
      exact AddSemigroupIdeal.mem_closure_of_mem j.property
    exact hj
  choose gen gen_ne_zero gen_mem gen_first using hexp
  have hexpand (r : I) (hr : r.val ≠ 0) :
      ∃ (j : Index) (d : LevelFourExponent N),
        d + j.val = completedLevelFourFirstExponent r.val hr := by
    have hfirst : completedLevelFourFirstExponent r.val hr ∈ E := ⟨r.val, hr, r.property, rfl⟩
    rw [hexponents] at hfirst
    obtain ⟨d, e, he, hsum⟩ := AddSemigroupIdeal.mem_closure''.mp hfirst
    exact ⟨⟨e, he⟩, d, hsum⟩
  choose pick shift pick_first using hexpand
  let correction (r : I) : Index → R :=
    if hr : r.val = 0 then 0 else Pi.single (pick r hr) (completedLevelFourMonomial N (shift r hr))
  have correction_zero (r : I) (hr : r.val = 0) : correction r = 0 := dif_pos hr
  have correction_sum (r : I) (hr : r.val ≠ 0) :
      (∑ j, correction r j * gen j) = completedLevelFourMonomial N (shift r hr) * gen (pick r hr) := by
    simp only [correction, dif_neg hr]
    rw [Finset.sum_eq_single (pick r hr)]
    · simp only [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · simp
  let next (r : I) : I := ⟨r.val - ∑ j, correction r j * gen j,
    I.sub_mem r.property (Submodule.sum_mem _ fun j _ => I.mul_mem_left _ (gen_mem j))⟩
  have generate (x : R) (hx : x ∈ I) : ∃ f : Index → R, x = ∑ j, f j * gen j := by
    let residue (n : ℕ) : I := Nat.rec ⟨x, hx⟩ (fun _ r => next r) n
    let acc (n : ℕ) (j : Index) : R := ∑ m ∈ Finset.range n, correction (residue m) j
    have step (n : ℕ) : (residue (n + 1)).val =
        (residue n).val - ∑ j, correction (residue n) j * gen j := rfl
    have acc_step (n : ℕ) (j : Index) : acc (n + 1) j = acc n j + correction (residue n) j :=
      Finset.sum_range_succ (fun m => correction (residue m) j) n
    have invariant (n : ℕ) : x = (residue n).val + ∑ j, acc n j * gen j := by
      induction n with
      | zero =>
        change x = x + ∑ j, acc 0 j * gen j
        simp [acc]
      | succ n ih =>
        rw [step]
        simp only [acc_step, add_mul, Finset.sum_add_distrib]
        exact ih.trans (by abel)
    have hzero (n : ℕ) (hn : (residue n).val = 0) : (residue (n + 1)).val = 0 := by
      rw [step, hn, correction_zero (residue n) hn]
      simp
    have hlt (n : ℕ) (hn : (residue n).val ≠ 0) (hn' : (residue (n + 1)).val ≠ 0) :
        toDegLex (completedLevelFourFirstExponent (residue n).val hn) <
          toDegLex (completedLevelFourFirstExponent (residue (n + 1)).val hn') := by
      let r := residue n
      let m := completedLevelFourMonomial N (shift r hn)
      let g := gen (pick r hn)
      have hstep : (residue (n + 1)).val = r.val - m * g := by
        rw [step, correction_sum r hn]
      have hsub : r.val - m * g ≠ 0 := fun hz => hn' (hstep.trans hz)
      obtain ⟨hprod, hfirst⟩ := completedLevelFourFirstExponent_mul
        (completedLevelFourMonomial_ne_zero (shift r hn)) (gen_ne_zero (pick r hn))
      have hsame : completedLevelFourFirstExponent r.val hn =
          completedLevelFourFirstExponent (m * g) hprod := by
        rw [hfirst, completedLevelFourFirstExponent_monomial, gen_first, pick_first]
      have hraise := completedLevelFourFirstExponent_lt_sub hn hprod hsub hsame
      rwa [firstExponent_congr hstep.symm hsub hn'] at hraise
    let maxDegree := exponents.sup (fun e => e.degree)
    let boxDegree := fun t => Fintype.card (LevelFourIndex (Fin (N + 1))) * (2 ^ t - 1)
    have hdeep (t : ℕ) : ∃ k, ∀ n ≥ k,
        proj t (residue n).val = 0 ∧ ∀ j, proj t (correction (residue n) j) = 0 := by
      obtain ⟨k, hk⟩ := exists_eventually_first_degree_gt (fun n => (residue n).val)
        hzero hlt (boxDegree t + maxDegree)
      refine ⟨k, fun n hkn => ?_⟩
      let r := residue n
      by_cases hz : r.val = 0
      · exact ⟨by rw [show (residue n).val = 0 from hz, map_zero], fun j => by
          rw [correction_zero (residue n) hz, Pi.zero_apply, map_zero]⟩
      have hdeg : boxDegree t + maxDegree < (completedLevelFourFirstExponent r.val hz).degree := hk n hkn hz
      refine ⟨levelFourAlgebraProject_eq_zero_of_first_degree_gt hz ((Nat.le_add_right _ _).trans_lt hdeg), ?_⟩
      intro j
      change proj t (correction r j) = 0
      simp only [correction, dif_neg hz]
      by_cases hj : j = pick r hz
      · subst j
        rw [Pi.single_eq_same]
        apply completedLevelFourMonomial_project_eq_zero_of_degree
        have hshift := congrArg Finsupp.degree (pick_first r hz)
        rw [map_add] at hshift
        have hgen : (pick r hz).val.degree ≤ maxDegree := Finset.le_sup (pick r hz).property
        change boxDegree t < (shift r hz).degree
        omega
      · rw [Pi.single_eq_of_ne hj, map_zero]
    have converge (j : Index) : ∃ f : R, ∀ t, ∃ k, ∀ n ≥ k, proj t (acc n j) = proj t f := by
      apply exists_levelFourCompletion_of_eventually_project_eq
      intro t
      obtain ⟨k, hk⟩ := hdeep t
      refine ⟨k, fun n hn => ?_⟩
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ m hm ih => rw [acc_step, map_add, (hk m hm).2 j, add_zero, ih]
    choose f hlimit using converge
    refine ⟨f, levelFourCompletion_ext_projection fun t => ?_⟩
    obtain ⟨k, hk⟩ := hdeep t
    choose start hstart using fun j => hlimit j t
    let n := max k (Finset.univ.sup start)
    have hr := (hk n (le_max_left _ _)).1
    have hfinal (j : Index) : proj t (acc n j) = proj t (f j) :=
      hstart j n ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))
    simpa only [map_add, map_sum, map_mul, hr, zero_add, hfinal] using congrArg (proj t) (invariant n)
  let gens := Finset.univ.image gen
  refine ⟨gens, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact gen_mem j
  · intro x hx
    obtain ⟨f, rfl⟩ := generate x hx
    exact Submodule.sum_mem _ fun j _ => (Ideal.span (↑gens : Set R)).mul_mem_left _
      (Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

theorem completedLevelFour_isNoetherianRing (N : ℕ) : IsNoetherianRing (LevelFourCompletion N) :=
  (isNoetherianRing_iff_ideal_fg _).mpr (completedLevelFour_ideal_fg N)

end

end QLDPCEncoding.CongruenceSeed
