import QLDPCEncoding.SliceDistance
import QLDPCEncoding.NativeLineDistance

/-!
# Short logicals from inverse-related local check spaces

The two diagonal supports have a single face per label. Summing over
addresses recovers the identity or inverse permutation. A projected
stabilizer can use only the original and flipped local row spaces.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode

noncomputable section

variable {A C D E F G : Type} [Group G] [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
  [Fintype C] [Fintype D] [Fintype E] [Fintype F]
variable (L : PairedLabels A G) (H : Matrix C A Bit) (J : Matrix D A Bit)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

def inverseLabelEquiv : Bits A ≃ₗ[Bit] Bits A := LinearEquiv.funCongrLeft Bit Bit L.inverse

@[simp] theorem inverseLabelEquiv_apply (x : Bits A) (a : A) : inverseLabelEquiv L x a = x (L.inverse a) := rfl

theorem inverseLabelEquiv_twice (x : Bits A) : inverseLabelEquiv L (inverseLabelEquiv L x) = x := by
  funext a
  exact congrArg x (L.involutive a)

private theorem pairing_inverseLabel (u v : Bits A) :
    wordPairing (inverseLabelEquiv L u) v = wordPairing u (inverseLabelEquiv L v) := by
  have hi (a : A) : L.inverse (L.inverse a) = a := L.involutive a
  simpa only [wordPairing_apply, dotProduct, inverseLabelEquiv_apply, hi] using
    (Equiv.sum_comp L.inverse (fun a => u a * v (L.inverse a)))

private def diagonalXPositions : A ↪ Face A A G :=
  ⟨fun a => (a, a, (L.generator a)⁻¹), fun _ _ h => congrArg Prod.fst h⟩

private def diagonalZPositions : A ↪ Face A A G :=
  ⟨fun a => (a, L.inverse a, 1), fun _ _ h => congrArg Prod.fst h⟩

private theorem corner_diagonalX (i : Bool) (a : A) :
    L.corner L (!i) i (diagonalXPositions L a) =
      (if i then a else L.inverse a, if i then L.inverse a else a, 1) := by
  cases i
  · change (L.inverse a, a, L.generator a * (L.generator a)⁻¹ * 1) = (L.inverse a, a, 1)
    simp
  · change (a, L.inverse a, 1 * (L.generator a)⁻¹ * L.generator a) = (a, L.inverse a, 1)
    simp

private theorem corner_diagonalZ (i : Bool) (a : A) :
    L.corner L i i (diagonalZPositions L a) =
      (if i then L.inverse a else a, if i then a else L.inverse a, 1) := by
  cases i
  · change (a, L.inverse a, (1 : G) * 1 * 1) = (a, L.inverse a, 1)
    simp
  · change (L.inverse a, L.inverse (L.inverse a), L.generator a * 1 * L.generator (L.inverse a)) =
      (L.inverse a, a, 1)
    simp [L.involutive a, L.generator_inverse]

private def supportWord (e : A ↪ Face A A G) : Bits (Face A A G) := by
  classical
  exact fun p => if p ∈ Set.range e then 1 else 0

/-- One face for each label, with the group address at its inverse translation. -/
def diagonalXWord : Bits (Face A A G) := supportWord (diagonalXPositions L)

/-- The same inverse-label pairing at the identity group address. -/
def diagonalZWord : Bits (Face A A G) := supportWord (diagonalZPositions L)

private theorem supportWord_hammingSupport (e : A ↪ Face A A G) :
    hammingSupport (supportWord e) = Finset.univ.map e := by
  classical
  ext p
  simp [hammingSupport, supportWord, Finset.mem_map, Set.mem_range]

theorem diagonalXWord_weight : HammingWeight (diagonalXWord L) = Fintype.card A := by
  change (hammingSupport (supportWord (diagonalXPositions L))).card = _
  rw [supportWord_hammingSupport, Finset.card_map, Finset.card_univ]

theorem diagonalZWord_weight : HammingWeight (diagonalZWord L) = Fintype.card A := by
  change (hammingSupport (supportWord (diagonalZPositions L))).card = _
  rw [supportWord_hammingSupport, Finset.card_map, Finset.card_univ]

private theorem pairing_supportWord (e : A ↪ Face A A G) (w : Bits (Face A A G)) :
    wordPairing w (supportWord e) = ∑ a, w (e a) := by
  classical
  have he (p : Face A A G) : p ∈ Set.range e ↔ p ∈ Finset.univ.map e := by
    simp [Finset.mem_map, Set.mem_range]
  have hf : (Finset.univ : Finset (Face A A G)).filter (fun p => p ∈ Finset.univ.map e) = Finset.univ.map e := by
    ext p
    simp
  simp only [wordPairing_apply, dotProduct, supportWord, he, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hf, Finset.sum_map]

private theorem matrixRow_mem_parityCode {I K : Type} [Fintype I] [Fintype K] (M : Matrix K I Bit) (k : K) :
    M k ∈ (parityCheckRowCode M.mulVecLin).carrier := by
  classical
  have h : parityCheckRow M.mulVecLin k = M k := by
    change transpose M.mulVecLin (Pi.single k 1) = _
    rw [transpose_mulVecLin]
    change M.transpose.mulVec (Pi.single k 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← h]
  exact parityCheckRow_mem_rowCode M.mulVecLin k

local notation "Frows" => LinearCode.carrier (parityCheckRowCode (Matrix.mulVecLin H))
local notation "Jrows" => LinearCode.carrier (parityCheckRowCode (Matrix.mulVecLin J))

private theorem relabel_matrixJRow_mem (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap) (d : D) :
    inverseLabelEquiv L (J d) ∈ Frows := by
  have hd : J d ∈ (Frows).map (inverseLabelEquiv L).toLinearMap := hrel ▸ matrixRow_mem_parityCode J d
  obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hd
  change inverseLabelEquiv L x = J d at he
  rw [← he, inverseLabelEquiv_twice]
  exact hx

private theorem relabel_matrixHRow_mem (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap) (c : C) :
    inverseLabelEquiv L (H c) ∈ Jrows := by
  rw [hrel]
  exact Submodule.mem_map.mpr ⟨H c, matrixRow_mem_parityCode H c, rfl⟩

private theorem diagonalX_pairing (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap)
    (j : Bool) (e : E) (d : D) (g : G) :
    wordPairing (cornerCheck L L (!j) j g (KA e).val (J d)) (diagonalXWord L) = 0 := by
  have hKA : (KA e).val ∈ (parityCheckRowCode H.mulVecLin).dual.carrier := by
    rw [parityCheckRowCode_dual_eq_kernelCode]
    exact (KA e).property
  have hp := ((parityCheckRowCode H.mulVecLin).mem_dual _).mp hKA _ (relabel_matrixJRow_mem L H J hrel d)
  rw [diagonalXWord, pairing_supportWord]
  by_cases hg : g = 1
  · subst g
    cases j
    · simpa only [cornerCheck, corner_diagonalX, Bool.false_eq_true, if_false, eq_self, if_true,
        wordPairing_apply, dotProduct, inverseLabelEquiv_apply] using
        (pairing_inverseLabel L (KA e).val (J d)).trans hp
    · simpa only [cornerCheck, corner_diagonalX, if_true, eq_self, wordPairing_apply, dotProduct,
        inverseLabelEquiv_apply] using hp
  · simp [cornerCheck, corner_diagonalX, Ne.symm hg]

private theorem diagonalZ_pairing (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap)
    (j : Bool) (c : C) (f : F) (g : G) :
    wordPairing (cornerCheck L L j j g (H c) (KB f).val) (diagonalZWord L) = 0 := by
  have hKB : (KB f).val ∈ (parityCheckRowCode J.mulVecLin).dual.carrier := by
    rw [parityCheckRowCode_dual_eq_kernelCode]
    exact (KB f).property
  have hp := ((parityCheckRowCode J.mulVecLin).mem_dual _).mp hKB _ (relabel_matrixHRow_mem L H J hrel c)
  rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply] at hp
  rw [diagonalZWord, pairing_supportWord]
  by_cases hg : g = 1
  · subst g
    cases j
    · simpa only [cornerCheck, corner_diagonalZ, Bool.false_eq_true, if_false, eq_self, if_true,
        wordPairing_apply, dotProduct, inverseLabelEquiv_apply] using
        (pairing_inverseLabel L (H c) (KB f).val).symm.trans hp
    · simpa only [cornerCheck, corner_diagonalZ, if_true, eq_self, wordPairing_apply, dotProduct,
        inverseLabelEquiv_apply] using hp
  · simp [cornerCheck, corner_diagonalZ, Ne.symm hg]

theorem diagonalXWord_is_cycle (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap) :
    (nativeZChecks L L H J KA) (diagonalXWord L) = 0 := by
  funext ⟨j, e, d, g⟩
  rw [← pairing_parityCheckRow (nativeZChecks L L H J KA), nativeZChecks_row]
  exact diagonalX_pairing L H J KA hrel j e d g

theorem diagonalZWord_is_cycle (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap) :
    (nativeXChecks L L H J KB) (diagonalZWord L) = 0 := by
  funext ⟨j, c, f, g⟩
  rw [← pairing_parityCheckRow (nativeXChecks L L H J KB), nativeXChecks_row]
  exact diagonalZ_pairing L H J KB hrel j c f g

private def addressMarginal : Bits (Face A A G) →ₗ[Bit] Bits (A × A) where
  toFun w p := ∑ g, w (p.1, p.2, g)
  map_add' x y := by
    funext p
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    funext p
    simp [Finset.mul_sum]

private def marginalColumn (b : A) : Bits (Face A A G) →ₗ[Bit] Bits A :=
  (LinearMap.funLeft Bit Bit fun a => (a, b)).comp addressMarginal

private def marginalRow (a : A) : Bits (Face A A G) →ₗ[Bit] Bits A :=
  (LinearMap.funLeft Bit Bit (Prod.mk a)).comp addressMarginal

private theorem addressMarginal_corner (l r : Bool) (g : G) (u v : Bits A) (a b : A) :
    addressMarginal (cornerCheck L L l r g u v) (a, b) =
      u (if l then L.inverse a else a) * v (if r then L.inverse b else b) := by
  let e : G ≃ G := (Equiv.mulLeft (if l then L.generator a else 1)).trans
    (Equiv.mulRight (if r then L.generator b else 1))
  let c := u (if l then L.inverse a else a) * v (if r then L.inverse b else b)
  let f : G → Bit := fun t => if t = g then c else 0
  change (∑ t, f (e t)) = c
  rw [Equiv.sum_comp e]
  simp [f]

private theorem diagonalXWord_apply (a b : A) (g : G) :
    diagonalXWord L (a, b, g) = if a = b ∧ g = (L.generator a)⁻¹ then 1 else 0 := by
  classical
  have he : (a, b, g) ∈ Set.range (diagonalXPositions L) ↔ a = b ∧ g = (L.generator a)⁻¹ := by
    constructor
    · rintro ⟨c, hc⟩
      change (c, c, (L.generator c)⁻¹) = (a, b, g) at hc
      have ha := congrArg Prod.fst hc
      have hb := congrArg (fun p => p.2.1) hc
      have ht := congrArg (fun p => p.2.2) hc
      exact ⟨ha.symm.trans hb, ht.symm.trans (congrArg (fun x => (L.generator x)⁻¹) ha)⟩
    · rintro ⟨he, ht⟩
      subst b
      subst g
      exact ⟨a, rfl⟩
  simp only [diagonalXWord, supportWord, he]

private theorem diagonalZWord_apply (a b : A) (g : G) :
    diagonalZWord L (a, b, g) = if b = L.inverse a ∧ g = 1 then 1 else 0 := by
  classical
  have he : (a, b, g) ∈ Set.range (diagonalZPositions L) ↔ b = L.inverse a ∧ g = 1 := by
    constructor
    · rintro ⟨c, hc⟩
      change (c, L.inverse c, 1) = (a, b, g) at hc
      have ha := congrArg Prod.fst hc
      have hb := congrArg (fun p => p.2.1) hc
      have ht := congrArg (fun p => p.2.2) hc
      exact ⟨hb.symm.trans (congrArg L.inverse ha), ht.symm⟩
    · rintro ⟨he, ht⟩
      subst b
      subst g
      exact ⟨a, rfl⟩
  simp only [diagonalZWord, supportWord, he]

private theorem diagonalX_marginal (b : A) : marginalColumn b (diagonalXWord L) = Pi.single b 1 := by
  funext a
  change (∑ g, diagonalXWord L (a, b, g)) = (Pi.single b (1 : Bit) : Bits A) a
  by_cases h : a = b <;> simp [diagonalXWord_apply, h, Pi.single_apply]

private theorem diagonalZ_marginal (a : A) : marginalRow a (diagonalZWord L) = Pi.single (L.inverse a) 1 := by
  funext b
  change (∑ g, diagonalZWord L (a, b, g)) = (Pi.single (L.inverse a) (1 : Bit) : Bits A) b
  by_cases h : b = L.inverse a <;> simp [diagonalZWord_apply, h, Pi.single_apply]

private def rowUnion {K : Type} [Fintype K] (M : Matrix K A Bit) : Submodule Bit (Bits A) :=
  let S := (parityCheckRowCode M.mulVecLin).carrier
  S ⊔ S.map (inverseLabelEquiv L).toLinearMap

private theorem rowUnion_finrank_le {K : Type} [Fintype K] (M : Matrix K A Bit) :
    Module.finrank Bit (rowUnion L M) ≤ 2 * Fintype.card K := by
  let S := (parityCheckRowCode M.mulVecLin).carrier
  have hr := LinearMap.finrank_range_add_finrank_ker (transpose M.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card] at hr
  have hS : Module.finrank Bit S ≤ Fintype.card K := by
    change Module.finrank Bit (LinearMap.range (transpose M.mulVecLin)) ≤ _
    omega
  have hm := Submodule.finrank_map_le (inverseLabelEquiv L).toLinearMap S
  have hs := Submodule.finrank_sup_add_finrank_inf_eq S (S.map (inverseLabelEquiv L).toLinearMap)
  calc
    _ ≤ Module.finrank Bit S + Module.finrank Bit ↥(S.map (inverseLabelEquiv L).toLinearMap) := by
      rw [← hs]
      exact Nat.le_add_right _ _
    _ ≤ Fintype.card K + Fintype.card K := Nat.add_le_add hS (hm.trans hS)
    _ = _ := (two_mul _).symm

private theorem rowUnion_omits_single {K : Type} [Fintype K] (M : Matrix K A Bit)
    (h : 2 * Fintype.card K < Fintype.card A) : ∃ a, Pi.single a 1 ∉ rowUnion L M := by
  classical
  by_contra! hn
  have htop : rowUnion L M = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    rw [← word_eq_sum_single w]
    apply Submodule.sum_mem
    intro a _
    have he : Pi.single a (w a) = w a • (Pi.single a (1 : Bit)) := by
      funext b
      by_cases hab : b = a <;> simp [Pi.single_apply, hab]
    rw [he]
    exact Submodule.smul_mem _ _ (hn a)
  have hdim := rowUnion_finrank_le L M
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  omega

private theorem nativeX_marginal_in_rowUnion (w : Bits (Face A A G))
    (hw : w ∈ (parityCheckRowCode (nativeXChecks L L H J KB)).carrier) (b : A) :
    marginalColumn b w ∈ rowUnion L H := by
  obtain ⟨y, hy⟩ := (mem_parityCheckRowCode_iff_exists_sum_rows (nativeXChecks L L H J KB) w).mp hw
  rw [hy, map_sum]
  apply Submodule.sum_mem
  rintro ⟨i, c, f, g⟩ _
  rw [map_smul, nativeXChecks_row]
  apply Submodule.smul_mem
  have he : marginalColumn b (cornerCheck L L i i g (H c) (KB f).val) =
      (KB f).val (if i then L.inverse b else b) • (if i then inverseLabelEquiv L (H c) else H c) := by
    funext a
    change addressMarginal (cornerCheck L L i i g (H c) (KB f).val) (a, b) = _
    rw [addressMarginal_corner]
    cases i <;> simp [Pi.smul_apply, mul_comm]
  rw [he]
  apply Submodule.smul_mem
  cases i
  · exact Submodule.mem_sup_left (matrixRow_mem_parityCode H c)
  · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨H c, matrixRow_mem_parityCode H c, rfl⟩)

private theorem nativeZ_marginal_in_rowUnion (w : Bits (Face A A G))
    (hw : w ∈ (parityCheckRowCode (nativeZChecks L L H J KA)).carrier) (a : A) :
    marginalRow a w ∈ rowUnion L J := by
  obtain ⟨y, hy⟩ := (mem_parityCheckRowCode_iff_exists_sum_rows (nativeZChecks L L H J KA) w).mp hw
  rw [hy, map_sum]
  apply Submodule.sum_mem
  rintro ⟨i, e, d, g⟩ _
  rw [map_smul, nativeZChecks_row]
  apply Submodule.smul_mem
  have he : marginalRow a (cornerCheck L L (!i) i g (KA e).val (J d)) =
      (KA e).val (if !i then L.inverse a else a) • (if i then inverseLabelEquiv L (J d) else J d) := by
    funext b
    change addressMarginal (cornerCheck L L (!i) i g (KA e).val (J d)) (a, b) = _
    rw [addressMarginal_corner]
    cases i <;> simp [Pi.smul_apply]
  rw [he]
  apply Submodule.smul_mem
  cases i
  · exact Submodule.mem_sup_left (matrixRow_mem_parityCode J d)
  · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨J d, matrixRow_mem_parityCode J d, rfl⟩)

theorem diagonalXWord_not_stabilizer (h : 2 * Fintype.card C < Fintype.card A) :
    diagonalXWord L ∉ (parityCheckRowCode (nativeXChecks L L H J KB)).carrier := by
  intro hs
  obtain ⟨b, hb⟩ := rowUnion_omits_single L H h
  exact hb (diagonalX_marginal L b ▸ nativeX_marginal_in_rowUnion L H J KB _ hs b)

theorem diagonalZWord_not_stabilizer (h : 2 * Fintype.card D < Fintype.card A) :
    diagonalZWord L ∉ (parityCheckRowCode (nativeZChecks L L H J KA)).carrier := by
  intro hs
  obtain ⟨b, hb⟩ := rowUnion_omits_single L J h
  obtain ⟨a, rfl⟩ := L.inverse.surjective b
  exact hb (diagonalZ_marginal L a ▸ nativeZ_marginal_in_rowUnion L H J KA _ hs a)

/-- The inverse-label obstruction holds over every finite group. -/
theorem inverseLabel_short_logicals (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap)
    (hF : 2 * Fintype.card C < Fintype.card A) (hJ : 2 * Fintype.card D < Fintype.card A) :
    ∃ dX dZ : ℕ,
      CSSXLogicalMinimumDistance (nativeZChecks L L H J KA) (nativeXChecks L L H J KB) dX ∧
      CSSZLogicalMinimumDistance (nativeZChecks L L H J KA) (nativeXChecks L L H J KB) dZ ∧
      dX ≤ Fintype.card A ∧ dZ ≤ Fintype.card A := by
  let P := nativeZChecks L L H J KA
  let Q := nativeXChecks L L H J KB
  have hxSub : (parityCheckRowCode Q).carrier ≤ (parityCheckKernelCode P).carrier := by
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    apply (parityCheckRows_orthogonal_iff_rowCode_le_dual Q P).mp
    intro q p
    rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
    exact nativeChecks_orthogonal L L H J KA KB p q
  have hzSub : (parityCheckRowCode P).carrier ≤ (parityCheckKernelCode Q).carrier := by
    rw [← parityCheckRowCode_dual_eq_kernelCode]
    exact (parityCheckRows_orthogonal_iff_rowCode_le_dual P Q).mp (nativeChecks_orthogonal L L H J KA KB)
  have hx : diagonalXWord L ∈ (parityCheckKernelCode P).carrier :=
    LinearMap.mem_ker.mpr (diagonalXWord_is_cycle L H J KA hrel)
  have hz : diagonalZWord L ∈ (parityCheckKernelCode Q).carrier :=
    LinearMap.mem_ker.mpr (diagonalZWord_is_cycle L H J KB hrel)
  have hxnot := diagonalXWord_not_stabilizer L H J KB hF
  have hznot := diagonalZWord_not_stabilizer L H J KA hJ
  obtain ⟨dX, hX⟩ := exists_relativeMinimumDistance_of_exists_mem_not_mem _ _ hxSub ⟨_, hx, hxnot⟩
  obtain ⟨dZ, hZ⟩ := exists_relativeMinimumDistance_of_exists_mem_not_mem _ _ hzSub ⟨_, hz, hznot⟩
  refine ⟨dX, dZ, hX, hZ, ?_, ?_⟩
  · rw [← diagonalXWord_weight L]
    obtain ⟨_, _, _, _, hmin⟩ := hX
    exact hmin _ hx hxnot
  · rw [← diagonalZWord_weight L]
    obtain ⟨_, _, _, _, hmin⟩ := hZ
    exact hmin _ hz hznot

private theorem inverseLabel_maps_local_kernel (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap)
    (x : Bits A) (hx : J.mulVecLin x = 0) : H.mulVecLin (inverseLabelEquiv L x) = 0 := by
  have hj : x ∈ (parityCheckRowCode J.mulVecLin).dual.carrier := by
    rw [parityCheckRowCode_dual_eq_kernelCode]
    exact LinearMap.mem_ker.mpr hx
  have hf : inverseLabelEquiv L x ∈ (parityCheckRowCode H.mulVecLin).dual.carrier := by
    apply ((parityCheckRowCode H.mulVecLin).mem_dual _).mpr
    intro y hy
    have hJ : inverseLabelEquiv L y ∈ Jrows := by
      rw [hrel]
      exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
    exact (pairing_inverseLabel L x y).trans (((parityCheckRowCode J.mulVecLin).mem_dual _).mp hj _ hJ)
  rw [parityCheckRowCode_dual_eq_kernelCode] at hf
  exact LinearMap.mem_ker.mp hf

/-- The two classical lines can have the stated linear distance on the
same inverse-related data that admit the short physical logicals. -/
theorem inverseLabel_line_distances [Nonempty A] (hrel : Jrows = (Frows).map (inverseLabelEquiv L).toLinearMap)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam)
    (hwalk : WalkNormBound (fun a => Equiv.mulRight (L.generator a)) lam)
    (hlocal : ∀ x : Bits A, H.mulVecLin x = 0 → x ≠ 0 → δ * Fintype.card A ≤ (HammingWeight x : ℝ)) :
    (∀ z : Line A G, (∀ i, L.leftEndpoint H i z = 0) → z ≠ 0 →
      δ * (δ - lam) * Fintype.card A * Fintype.card G ≤ (HammingWeight z : ℝ)) ∧
    (∀ z : Line A G, (∀ i, L.rightEndpoint J i z = 0) → z ≠ 0 →
      δ * (δ - lam) * Fintype.card A * Fintype.card G ≤ (HammingWeight z : ℝ)) := by
  have hj : ∀ x : Bits A, J.mulVecLin x = 0 → x ≠ 0 → δ * Fintype.card A ≤ (HammingWeight x : ℝ) := by
    intro x hx hn
    have hne : inverseLabelEquiv L x ≠ 0 := fun he => hn ((inverseLabelEquiv L).injective (he.trans (map_zero _).symm))
    have hw : HammingWeight (inverseLabelEquiv L x) = HammingWeight x :=
      QEC.Coding.QuantumTanner.hammingWeight_comp_equiv L.inverse x
    have hv := hlocal _ (inverseLabel_maps_local_kernel L H J hrel x hx) hne
    rwa [hw] at hv
  exact ⟨nativeLeftLine_distance L H hδ hlam hwalk hlocal, nativeRightLine_distance L J hδ hlam hwalk hj⟩

end

end QLDPCEncoding
