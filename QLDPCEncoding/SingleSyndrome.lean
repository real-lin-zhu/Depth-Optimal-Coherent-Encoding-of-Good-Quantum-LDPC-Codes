import QLDPCEncoding.Algebra
import QEC.Coding.CodeReduction.Classical.Distance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace QLDPCEncoding.SingleSyndrome
open QEC.Coding QEC.Coding.ClassicalWeightReduction Finset
set_option maxHeartbeats 800000
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable {L : Type} [AddCommGroup L] [Module Bit L]

private theorem active (M : Bits I →ₗ[Bit] L) (hm : Function.Surjective M)
    (s : Finset I) (hs : ∀ i, M (Pi.single i 1) ≠ 0 → i ∈ s) :
    Module.finrank Bit L ≤ s.card := by
  let f := (Pi.basisFun Bit s).constr Bit (fun i => M (Pi.single i.val 1))
  let g : Bits I →ₗ[Bit] Bits s := LinearMap.pi fun i => LinearMap.proj i.val
  have h : M = f.comp g := by
    apply (Pi.basisFun Bit I).ext
    intro i
    rw [Pi.basisFun_apply, LinearMap.comp_apply]
    by_cases hi : i ∈ s
    · have e : g (Pi.single i 1) = (Pi.basisFun Bit s) ⟨i, hi⟩ := by
        funext j
        simp [g, Pi.single_apply, Subtype.ext_iff]
      rw [e]
      unfold f
      rw [Module.Basis.constr_basis]
    · have e : g (Pi.single i 1) = 0 := by
        funext j
        simp [g, show j.val ≠ i from fun h => hi (h ▸ j.property)]
      rw [e, map_zero]
      exact not_ne_iff.mp (mt (hs i) hi)
  have hf : Function.Surjective f := by
    rw [h] at hm
    intro y
    obtain ⟨x, hx⟩ := hm y
    exact ⟨g x, hx⟩
  have b := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at b
  exact b

omit [DecidableEq I] in
private theorem charge (s : Finset I) (N : I → Finset A) (w : ℕ)
    (hw : ∀ a, (univ.filter fun i => a ∈ N i).card ≤ w) (v : A → ℕ) :
    ∑ i ∈ s, ∑ a ∈ N i, v a ≤ w * ∑ a, v a := by
  calc
    _ ≤ ∑ i, ∑ a ∈ N i, v a := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i, ∑ a, if a ∈ N i then v a else 0 := by simp
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro a _
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hw a)

/-- Proposition 1. The logical quotient is given by any surjective linear map
on the kernel. The first bound applies in particular to minimum-weight columns.
Both inequalities are stated without division. -/
theorem bounds (H : Bits I →ₗ[Bit] Bits A) (π : H.ker →ₗ[Bit] L)
    (hπ : Function.Surjective π) (d q w : ℕ) (hd : 1 < d)
    (hDist : ∀ x : H.ker, π x ≠ 0 → d ≤ HammingWeight x.val)
    (T : Bits A →ₗ[Bit] Bits I) (ht : ∀ x, H (T x) = x)
    (hq : ∀ i, HammingWeight (H (Pi.single i 1)) ≤ q)
    (hw : ∀ a, (univ.filter fun i => a ∈ hammingSupport (H (Pi.single i 1))).card ≤ w) :
    let μ := fun a => HammingWeight (T (Pi.single a 1))
    Module.finrank Bit L ≤ w * (univ.filter fun a => d - 1 ≤ q * μ a).card ∧
    Module.finrank Bit L * (d - 1) ≤ w * ∑ a, μ a := by
  classical
  intro μ
  let P := (LinearMap.id + T.comp H).codRestrict H.ker (by
    intro x
    simp [LinearMap.mem_ker, ht, binary_add_self])
  let M := π.comp P
  have hm : Function.Surjective M := by
    intro y
    obtain ⟨x, rfl⟩ := hπ y
    refine ⟨x.val, congrArg π ?_⟩
    apply Subtype.ext
    change x.val + T (H x.val) = x.val
    rw [LinearMap.mem_ker.mp x.property, map_zero, add_zero]
  let s := univ.filter fun i => M (Pi.single i 1) ≠ 0
  let N := fun i => hammingSupport (H (Pi.single i 1))
  have hk := active M hm s (fun i hi => mem_filter.mpr ⟨mem_univ _, hi⟩)
  have col (i : I) (hi : i ∈ s) : d - 1 ≤ ∑ a ∈ N i, μ a := by
    let x : Bits I := Pi.single i 1
    have h := hDist (P x) (mem_filter.mp hi).2
    change d ≤ HammingWeight (x + T (H x)) at h
    have h1 := (h.trans (HammingWeight_add_le _ _)).trans
      (Nat.add_le_add_right (HammingWeight_single_le_one (F := Bit) i) _)
    have he : T (H x) = ∑ a ∈ N i, T (Pi.single a 1) := by
      refine (congrArg T (word_eq_sum_hammingSupport_single (H x))).trans ?_
      rw [map_sum]
      apply sum_congr rfl
      intro a ha
      have ha' : H x a ≠ 0 := (mem_filter.mp ha).2
      have hb : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
      rw [hb _ ha']
    rw [he] at h1
    exact le_trans (by omega : d - 1 ≤ HammingWeight (∑ a ∈ N i, T (Pi.single a 1)))
      (HammingWeight_finset_sum_le _ _)
  constructor
  · let v := fun a => if d - 1 ≤ q * μ a then 1 else 0
    have h : ∀ i ∈ s, 1 ≤ ∑ a ∈ N i, v a := by
      intro i hi
      have hex : ∃ a ∈ N i, d - 1 ≤ q * μ a := by
        by_contra! h
        have hc := col i hi
        have hn : (N i).Nonempty := by
          by_contra he
          rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hc
          omega
        obtain ⟨a, ha, hmax⟩ := exists_max_image (N i) μ hn
        have hu : ∑ b ∈ N i, μ b ≤ q * μ a := by
          calc
            _ ≤ ∑ _b ∈ N i, μ a := sum_le_sum hmax
            _ = (N i).card * μ a := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ (hq i)
        exact (h a ha).not_ge (hc.trans hu)
      obtain ⟨a, ha, he⟩ := hex
      simpa only [v, if_pos he] using (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) ha)
    have hc := (sum_le_sum h).trans (charge s N w hw v)
    simp only [v, ← card_filter, sum_const, smul_eq_mul, mul_one] at hc
    exact hk.trans hc
  · have hc := (sum_le_sum col).trans (charge s N w hw μ)
    rw [sum_const, smul_eq_mul] at hc
    exact (Nat.mul_le_mul_right _ hk).trans hc

/-- Choose all lightest preimages simultaneously and extend linearly. -/
theorem minimumSection (H : Bits I →ₗ[Bit] Bits A) (hs : Function.Surjective H) :
    ∃ T : Bits A →ₗ[Bit] Bits I, (∀ x, H (T x) = x) ∧
      ∀ a (x : Bits I), H x = Pi.single a 1 →
        HammingWeight (T (Pi.single a 1)) ≤ HammingWeight x := by
  classical
  have ex (a : A) : ∃ v : Bits I, H v = Pi.single a 1 ∧
      ∀ x, H x = Pi.single a 1 → HammingWeight v ≤ HammingWeight x := by
    let S := univ.filter fun x => H x = Pi.single a 1
    obtain ⟨x, hx⟩ := hs (Pi.single a 1)
    obtain ⟨v, hv, hm⟩ := exists_min_image S HammingWeight
      ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    exact ⟨v, (mem_filter.mp hv).2, fun y hy => hm y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
  choose v hv hmin using ex
  let T := (Pi.basisFun Bit A).constr Bit v
  have he (a : A) : T (Pi.single a 1) = v a := by
    simpa only [Pi.basisFun_apply] using (Pi.basisFun Bit A).constr_basis Bit v a
  have ht : H.comp T = LinearMap.id := by
    apply (Pi.basisFun Bit A).ext
    intro i
    rw [Pi.basisFun_apply, LinearMap.comp_apply, he, hv, LinearMap.id_apply]
  refine ⟨T, fun x => LinearMap.congr_fun ht x, fun a x hx => ?_⟩
  rw [he]
  exact hmin a x hx

end
end QLDPCEncoding.SingleSyndrome
