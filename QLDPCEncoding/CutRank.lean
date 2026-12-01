import QLDPCEncoding.Algebra
import QEC.Coding.CodeReduction.Classical.Distance
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Restricted inverse maps and short codewords

Cut ranks are dimensions of ranges of actual coordinate restrictions.
The short-word bound uses Lean-QECert's Hamming weight on the message
and parity registers.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

variable {I O J : Type*}

def extendWord [DecidableEq I] (s : Finset I) : Bits s →ₗ[Bit] Bits I where
  toFun x i := if hi : i ∈ s then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]

private def readWord (s : Finset I) : Bits I →ₗ[Bit] Bits s where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem read_extend [DecidableEq I] (s : Finset I) (x : Bits s) :
    readWord s (extendWord s x) = x := by
  funext i
  exact dif_pos i.property

private theorem extend_read [DecidableEq I] (s : Finset I) (x : Bits I)
    (h : ∀ i ∉ s, x i = 0) : extendWord s (readWord s x) = x := by
  funext i
  by_cases hi : i ∈ s
  · exact dif_pos hi
  · exact (dif_neg hi).trans (h i hi).symm

private theorem extend_off [DecidableEq I] (s : Finset I) (x : Bits s) {i : I}
    (hi : i ∉ s) : extendWord s x i = 0 := dif_neg hi

private theorem extend_single [DecidableEq I] (s : Finset I) (j : s) :
    extendWord s (Pi.single j (1 : Bit)) = Pi.single j.val 1 := by
  funext i
  by_cases h : i ∈ s
  · change (if hi : i ∈ s then (show Bits s from Pi.single j 1) ⟨i, hi⟩ else 0) = _
    rw [dif_pos h]
    simp [Pi.single_apply, Subtype.ext_iff]
  · have hne : i ≠ j.val := fun h' => h (h' ▸ j.property)
    rw [extend_off s _ h]
    simp [hne]

private def readOutside (v : Finset O) : Bits O →ₗ[Bit] Bits {i : O // i ∉ v} where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readOutside_eq_zero (v : Finset O) (x : Bits O) :
    readOutside v x = 0 ↔ ∀ i ∉ v, x i = 0 := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.property

/-- The cut submatrix with input columns in `u` and output rows outside `v`. -/
def cutMap [DecidableEq I] (A : Bits I →ₗ[Bit] Bits O) (u : Finset I) (v : Finset O) :
    Bits u →ₗ[Bit] Bits {i : O // i ∉ v} :=
  (readOutside v).comp (A.comp (extendWord u))

def cutRank [DecidableEq I] (A : Bits I →ₗ[Bit] Bits O) (u : Finset I) (v : Finset O) : ℕ :=
  Module.finrank Bit (LinearMap.range (cutMap A u v))

/-- A forward cut and its inverse have the same rank in matched coordinates. -/
theorem matched_cutRank_eq [DecidableEq I] (M : Bits I ≃ₗ[Bit] Bits I) (s : Finset I) :
    cutRank M.symm.toLinearMap s s = cutRank M.toLinearMap s s := by
  let forward := cutMap M.toLinearMap s s
  let backward := cutMap M.symm.toLinearMap s s
  have hf (x : forward.ker) :
      extendWord s (readWord s (M (extendWord s x.val))) = M (extendWord s x.val) :=
    extend_read s _ ((readOutside_eq_zero s _).mp x.property)
  have hb (x : backward.ker) :
      extendWord s (readWord s (M.symm (extendWord s x.val))) = M.symm (extendWord s x.val) :=
    extend_read s _ ((readOutside_eq_zero s _).mp x.property)
  let f : forward.ker →ₗ[Bit] backward.ker :=
    (((readWord s).comp (M.toLinearMap.comp (extendWord s))).comp forward.ker.subtype).codRestrict
      backward.ker fun x => by
        change readOutside s (M.symm (extendWord s (readWord s (M (extendWord s x.val))))) = 0
        rw [hf, M.symm_apply_apply, readOutside_eq_zero]
        exact fun _ hi => extend_off s x.val hi
  let b : backward.ker →ₗ[Bit] forward.ker :=
    (((readWord s).comp (M.symm.toLinearMap.comp
        (extendWord s))).comp backward.ker.subtype).codRestrict forward.ker fun x => by
      change readOutside s (M (extendWord s (readWord s (M.symm (extendWord s x.val))))) = 0
      rw [hb, M.apply_symm_apply, readOutside_eq_zero]
      exact fun _ hi => extend_off s x.val hi
  let e : forward.ker ≃ₗ[Bit] backward.ker :=
    LinearEquiv.ofLinearMap f b
      (by ext x : 1; apply Subtype.ext; change readWord s (M (extendWord s
            (readWord s (M.symm (extendWord s x.val))))) = x.val
          rw [hb, M.apply_symm_apply, read_extend])
      (by ext x : 1; apply Subtype.ext; change readWord s (M.symm (extendWord s
            (readWord s (M (extendWord s x.val))))) = x.val
          rw [hf, M.symm_apply_apply, read_extend])
  have h₁ := forward.finrank_range_add_finrank_ker
  have h₂ := backward.finrank_range_add_finrank_ker
  change Module.finrank Bit backward.range = Module.finrank Bit forward.range
  rw [e.finrank_eq] at h₁
  omega

variable [Fintype I] [Fintype O] [Fintype J] [DecidableEq I] [DecidableEq O] [DecidableEq J]

/-- Taking a coordinate cut cannot increase the rank of the map. -/
theorem cutRank_le_finrank (A : Bits I →ₗ[Bit] Bits O) (u : Finset I) (v : Finset O) :
    cutRank A u v ≤ Module.finrank Bit A.range := by
  let f := (readOutside v).comp A.range.subtype
  let g := A.rangeRestrict.comp (extendWord u)
  have hc : cutMap A u v = f.comp g := by ext x i; rfl
  rw [cutRank, hc]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (LinearMap.finrank_range_le f)

theorem cutRank_add_le (A B : Bits I →ₗ[Bit] Bits O) (u : Finset I) (v : Finset O) :
    cutRank (A + B) u v ≤ cutRank A u v + cutRank B u v := by
  have hs : (cutMap (A + B) u v).range ≤ (cutMap A u v).range ⊔ (cutMap B u v).range := by
    rintro _ ⟨x, rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨cutMap A u v x, LinearMap.mem_range_self _ _, cutMap B u v x, LinearMap.mem_range_self _ _, ?_⟩
    simp [cutMap, LinearMap.add_apply, map_add]
  exact (Submodule.finrank_mono hs).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- If only columns in `active` can cross a coordinate cut, its rank
is at most the number of active columns. -/
theorem cutRank_le_activeColumns (A : Bits I →ₗ[Bit] Bits O) (u active : Finset I) (v : Finset O)
    (hzero : ∀ i ∈ u, i ∉ active → ∀ o ∉ v, A (Pi.single i 1) o = 0) :
    cutRank A u v ≤ active.card := by
  classical
  let f := cutMap A active v
  let g := (readWord active).comp (extendWord u)
  have hcol (i : u) :
      cutMap A u v (Pi.single i 1) = (f.comp g) (Pi.single i 1) := by
    change readOutside v (A (extendWord u (Pi.single i 1))) =
      readOutside v (A (extendWord active (readWord active (extendWord u (Pi.single i 1)))))
    rw [extend_single]
    by_cases hi : i.val ∈ active
    · rw [extend_read active _ (fun j hj => by
        simp [Pi.single_apply, show j ≠ i.val from fun h => hj (h.symm ▸ hi)])]
    · have hm : readWord active (Pi.single i.val (1 : Bit)) = 0 := by
        funext j
        simp [readWord, Pi.single_apply, show j.val ≠ i.val from fun h => hi (h ▸ j.property)]
      rw [hm, map_zero, map_zero, map_zero, readOutside_eq_zero]
      exact hzero i i.property hi
  have hEq : cutMap A u v = f.comp g := by
    apply (Pi.basisFun Bit u).ext
    intro i
    simpa only [Pi.basisFun_apply] using hcol i
  rw [cutRank, hEq]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    ((LinearMap.finrank_range_le f).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]))

private theorem weight_le_card_of_supported {A : Type*} [Fintype A]
    (s : Finset A) (x : Bits A) (h : ∀ i ∉ s, x i = 0) : HammingWeight x ≤ s.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra hn
  simpa [hammingSupport, h i hn] using hi

/-- More captured loads than the cut rank give a short nonzero message
supported on those loads whose parity word stays inside the output cut. -/
theorem supported_short_word_of_cut (A : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (u : Finset I) (v : Finset O) (loads : Finset J) (b : ℕ)
    (hload : ∀ j ∈ loads, ∀ i ∉ u, W (Pi.single j 1) i = 0)
    (hrank : cutRank A u v ≤ b) (hcount : b < loads.card) :
    ∃ z : Bits J, z ≠ 0 ∧ HammingWeight z ≤ b + 1 ∧ (∀ j ∉ loads, z j = 0) ∧
      ∀ i ∉ v, A (W z) i = 0 := by
  classical
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcount)
  have hw (x : Bits s) : ∀ i ∉ u, W (extendWord s x) i = 0 := by
    intro i hi
    have hcol (j : s) : W (extendWord s (Pi.single j (x j))) i = 0 := by
      have hsingle : Pi.single j (x j) = x j • Pi.single j (1 : Bit) := by
        funext k
        by_cases hk : k = j <;> simp [hk]
      rw [hsingle, map_smul, map_smul, extend_single, Pi.smul_apply,
        hload j (hs j.property) i hi, smul_zero]
    rw [← word_eq_sum_single x, map_sum, map_sum, Finset.sum_apply]
    simp [hcol]
  let T := (cutMap A u v).comp ((readWord u).comp (W.comp (extendWord s)))
  have hT : Module.finrank Bit T.range ≤ b :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hrank
  have hn : T.ker ≠ ⊥ := by
    intro h
    have he := T.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hsize] at he
    omega
  rcases (Submodule.ne_bot_iff _).mp hn with ⟨x, hx, hnonzero⟩
  refine ⟨extendWord s x, ?_, ?_, ?_, ?_⟩
  · intro hz
    apply hnonzero
    have h := congrArg (readWord s) hz
    simpa only [read_extend, map_zero] using h
  · change HammingWeight (extendWord s x) ≤ b.succ
    rw [← hsize]
    exact weight_le_card_of_supported s _ (fun _ => extend_off s x)
  · intro j hj
    exact extend_off s x (fun hs' => hj (hs hs'))
  · apply (readOutside_eq_zero v _).mp
    change readOutside v (A (extendWord u (readWord u (W (extendWord s x))))) = 0 at hx
    rwa [extend_read u _ (hw x)] at hx

theorem short_word_of_cut (A : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (u : Finset I) (v : Finset O) (loads : Finset J) (b : ℕ)
    (hload : ∀ j ∈ loads, ∀ i ∉ u, W (Pi.single j 1) i = 0)
    (hrank : cutRank A u v ≤ b) (hcount : b < loads.card) :
    ∃ z : Bits J, z ≠ 0 ∧ HammingWeight z ≤ b + 1 ∧ ∀ i ∉ v, A (W z) i = 0 := by
  obtain ⟨z, hn, hw, _, hzero⟩ := supported_short_word_of_cut A W u v loads b hload hrank hcount
  exact ⟨z, hn, hw, hzero⟩

/-- The finite cut bound of Appendix G, using truncated subtraction. -/
theorem cutRank_lower_bound (A : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (u : Finset I) (v : Finset O) (loads : Finset J) (d : ℕ)
    (hload : ∀ j ∈ loads, ∀ i ∉ u, W (Pi.single j 1) i = 0)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (A (W z))) :
    min loads.card (d - v.card - 1) ≤ cutRank A u v := by
  by_cases h : loads.card ≤ cutRank A u v
  · exact (min_le_left _ _).trans h
  · obtain ⟨z, hz, hw, hv⟩ := short_word_of_cut A W u v loads _ hload le_rfl (lt_of_not_ge h)
    have hp := weight_le_card_of_supported v _ hv
    have hdist := hd z hz
    exact (min_le_right _ _).trans (by omega)

/-- A sparse coordinate change increases Hamming weight by at most its
maximum column weight. -/
theorem weight_apply_le_column_bound (C : Bits I →ₗ[Bit] Bits O) (c : ℕ)
    (hC : ∀ i, HammingWeight (C (Pi.single i 1)) ≤ c) (x : Bits I) :
    HammingWeight (C x) ≤ c * HammingWeight x := by
  have hx : C x = ∑ i ∈ hammingSupport x, C (Pi.single i (x i)) :=
    (congrArg C (word_eq_sum_hammingSupport_single x)).trans (map_sum _ _ _)
  rw [hx]
  calc
    _ ≤ ∑ i ∈ hammingSupport x, HammingWeight (C (Pi.single i (x i))) :=
      HammingWeight_finset_sum_le _ _
    _ ≤ ∑ _i ∈ hammingSupport x, c := by
      apply Finset.sum_le_sum
      intro i _
      have hs : Pi.single i (x i) = x i • Pi.single i (1 : Bit) := by
        funext j
        by_cases h : j = i <;> simp [h]
      rw [hs, map_smul]
      exact (HammingWeight_smul_le _ _).trans (hC i)
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

/-- A matched cut with a sparse change of parity coordinates has the
same short-word consequence, with the parity cost scaled by `c`. -/
theorem feedback_rank_of_cut (M : Bits I ≃ₗ[Bit] Bits I)
    (C : Bits I →ₗ[Bit] Bits O) (W : Bits J →ₗ[Bit] Bits I)
    (v : Finset I) (loads : Finset J) (c b d : ℕ)
    (hC : ∀ i, HammingWeight (C (Pi.single i 1)) ≤ c)
    (hload : ∀ j ∈ loads, ∀ i ∉ v, W (Pi.single j 1) i = 0)
    (hcut : cutRank M.toLinearMap v v ≤ b)
    (hd : ∀ z : Bits J, z ≠ 0 → d ≤ HammingWeight z + HammingWeight (C (M.symm (W z)))) :
    min loads.card (d - c * v.card - 1) ≤ b := by
  by_cases h : loads.card ≤ b
  · exact (min_le_left _ _).trans h
  · have hb : cutRank M.symm.toLinearMap v v ≤ b := (matched_cutRank_eq M v).le.trans hcut
    obtain ⟨z, hz, hw, hv⟩ :=
      short_word_of_cut M.symm.toLinearMap W v v loads b hload hb (lt_of_not_ge h)
    have hp := weight_le_card_of_supported v _ hv
    have hc := (weight_apply_le_column_bound C c hC (M.symm (W z))).trans
      (Nat.mul_le_mul_left c hp)
    have hdist := hd z hz
    exact (min_le_right _ _).trans (by omega)

end

end QLDPCEncoding
