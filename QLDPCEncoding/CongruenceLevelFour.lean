import QLDPCEncoding.CongruencePowerSubgroups

/-!
# The level-four congruence tower

At level `t` the group is the kernel of reduction modulo four in the
determinant-one matrices modulo `2^(t+2)`. The reduction maps and the
generator choices are compatible throughout the tower. Squaring after
the first level preserves the trace-zero digit.
-/

namespace QLDPCEncoding.CongruenceSeed

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The finite level-four kernel with `t` remaining binary digits per
trace-zero coordinate. The group at level zero is trivial. -/
abbrev LevelFour (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :=
  filtration I (t + 1) 1

/-- Reduce a level-four kernel to a lower level. -/
def levelFourReduce (s t : ℕ) (h : s ≤ t) : LevelFour I t →* LevelFour I s where
  toFun g := ⟨reduceGroup (s + 1) (t + 1) (Nat.succ_le_succ h) g.1, by
    have hg := g.2
    change g.1 ∈ filtration I (t + 1) 1 at hg
    change reduceGroup (s + 1) (t + 1) (Nat.succ_le_succ h) g.1 ∈ filtration I (s + 1) 1
    rw [filtration_eq_ker (Nat.le_add_left 1 t)] at hg
    rw [filtration_eq_ker (Nat.le_add_left 1 s)]
    change reduceGroup 1 (s + 1) _ (reduceGroup (s + 1) (t + 1) _ g.1) = 1
    rw [reduceGroup_apply_trans]
    exact hg⟩
  map_one' := Subtype.ext (map_one (reduceGroup (s + 1) (t + 1) (Nat.succ_le_succ h)))
  map_mul' g k := Subtype.ext (map_mul (reduceGroup (s + 1) (t + 1) (Nat.succ_le_succ h)) g.1 k.1)

@[simp] theorem levelFourReduce_self (t : ℕ) (g : LevelFour I t) :
    levelFourReduce t t le_rfl g = g :=
  Subtype.ext (Subtype.ext (Subtype.ext (Matrix.ext fun i j => reduceLevel_self (t + 1) (g.1.1.1 i j))))

theorem levelFourReduce_apply_trans (s u t : ℕ) (hs : s ≤ u) (hu : u ≤ t) (g : LevelFour I t) :
    levelFourReduce s u hs (levelFourReduce u t hu g) = levelFourReduce s t (hs.trans hu) g :=
  Subtype.ext (reduceGroup_apply_trans (s + 1) (u + 1) (t + 1)
    (Nat.succ_le_succ hs) (Nat.succ_le_succ hu) g.1)

theorem levelFourReduce_eq_one_iff (s t : ℕ) (h : s ≤ t) (g : LevelFour I t) :
    levelFourReduce s t h g = 1 ↔ g.1 ∈ filtration I (t + 1) (s + 1) := by
  rw [filtration_eq_ker (Nat.succ_le_succ h)]
  exact ⟨fun hg => congrArg Subtype.val hg, fun hg => Subtype.ext hg⟩

theorem levelFourReduce_surjective [Nonempty I] (s t : ℕ) (h : s ≤ t) :
    Function.Surjective (levelFourReduce (I := I) s t h) := by
  intro g
  obtain ⟨a, ha⟩ := reduceGroup_surjective (s + 1) (t + 1) (Nat.succ_le_succ h) g.1
  have hmem : a ∈ filtration I (t + 1) 1 := by
    have hg := g.2
    change g.1 ∈ filtration I (s + 1) 1 at hg
    rw [filtration_eq_ker (Nat.le_add_left 1 s)] at hg
    rw [filtration_eq_ker (Nat.le_add_left 1 t)]
    change reduceGroup 1 (t + 1) _ a = 1
    rw [← reduceGroup_apply_trans 1 (s + 1) (t + 1) (Nat.le_add_left 1 s)
      (Nat.succ_le_succ h), ha]
    exact hg
  exact ⟨⟨a, hmem⟩, Subtype.ext ha⟩

@[simp] theorem card_levelFour (N t : ℕ) :
    Nat.card (LevelFour (Fin (N + 1)) t) = 2 ^ (((N + 1) ^ 2 - 1) * t) := by
  rw [LevelFour, card_filtration_fin_succ N (t + 1) 1 (Nat.le_add_left 1 t), Nat.add_sub_cancel]

theorem levelFour_zero_eq_one (g : LevelFour I 0) : g = 1 := by
  have hg := g.2
  change g.1 ∈ filtration I 1 1 at hg
  rw [filtration_last, Subgroup.mem_bot] at hg
  exact Subtype.ext hg

/-- The `2^k`-th power of a level-four element belongs to the layer
at index `k+1` in the full seed. -/
def levelFourPowInLayer {t : ℕ} (g : LevelFour I t) (k : ℕ) : filtration I (t + 1) (k + 1) :=
  ⟨g.1 ^ (2 ^ k : ℕ), by
    simpa only [Nat.add_comm] using dyadic_power_mem_filtration 1 k g.2⟩

@[simp] theorem levelFour_pow_card_coordinate {t : ℕ} (g : LevelFour I t) :
    g ^ (2 ^ t : ℕ) = 1 := by
  apply Subtype.ext
  have hg := (levelFourPowInLayer g t).2
  change g.1 ^ (2 ^ t : ℕ) ∈ filtration I (t + 1) (t + 1) at hg
  rwa [filtration_last, Subgroup.mem_bot] at hg

private theorem levelFourPowInLayer_succ {t : ℕ} (g : LevelFour I t) (k : ℕ) :
    filtrationSquare (levelFourPowInLayer g k) = levelFourPowInLayer g (k + 1) := by
  apply Subtype.ext
  change (g.1 ^ (2 ^ k : ℕ)) ^ 2 = g.1 ^ (2 ^ (k + 1) : ℕ)
  rw [pow_succ (2 : ℕ) k, pow_mul]

/-- Every dyadic power inside the level-four tower carries the same
trace-zero basis coordinate into its first nonzero layer. -/
theorem levelFourPowInLayer_digit {t k : ℕ} (h : k < t) (g : LevelFour I t) :
    filtrationDigit (t + 1) (k + 1) (Nat.succ_lt_succ h) (levelFourPowInLayer g k) =
      filtrationDigit (t + 1) 1 (by omega) g := by
  induction k with
  | zero =>
    have he : levelFourPowInLayer g 0 = g := by
      apply Subtype.ext
      change g.1 ^ (2 ^ 0 : ℕ) = g.1
      rw [pow_zero, pow_one]
    rw [he]
  | succ k ih =>
    have hsq := filtrationDigit_square (t + 1) (k + 1) (Nat.succ_lt_succ h) (levelFourPowInLayer g k)
    apply Subtype.ext
    simpa only [levelFourPowInLayer_succ, if_neg (Nat.succ_ne_zero k), ih (Nat.lt_of_succ_lt h)] using hsq

theorem levelFour_last_commute {t : ℕ} (g : LevelFour I t) (a : filtration I (t + 1) t) :
    Commute g.1 a.1 := by
  apply commutatorElement_eq_one_iff_commute.mp
  have h := commutator_mem_filtration 1 t g.2 a.2
  rwa [filtration, dif_neg (by omega : ¬ 1 + t + 1 ≤ t + 1), Subgroup.mem_bot] at h

section Generators

variable (I) [Nonempty I]

abbrev LevelFourIndex := Fin (Module.finrank (ZMod 2) (TraceZero I))

private noncomputable def liftLevelFour (g : LevelFour I 1) : (t : ℕ) → LevelFour I (t + 1)
  | 0 => g
  | t + 1 => Classical.choose (levelFourReduce_surjective (t + 1) (t + 2)
      (Nat.le_succ (t + 1)) (liftLevelFour g t))

private theorem liftLevelFour_step (g : LevelFour I 1) (t : ℕ) :
    levelFourReduce (t + 1) (t + 2) (Nat.le_succ (t + 1)) (liftLevelFour I g (t + 1)) =
      liftLevelFour I g t :=
  Classical.choose_spec (levelFourReduce_surjective _ _ _ _)

private theorem liftLevelFour_reduce (g : LevelFour I 1) {s t : ℕ} (h : s ≤ t) :
    levelFourReduce (s + 1) (t + 1) (Nat.succ_le_succ h) (liftLevelFour I g t) =
      liftLevelFour I g s := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero h
    subst s
    exact levelFourReduce_self _ _
  | succ t ih =>
    by_cases hs : s ≤ t
    · rw [← levelFourReduce_apply_trans (s + 1) (t + 1) (t + 2) (Nat.succ_le_succ hs)
        (Nat.le_succ (t + 1)), liftLevelFour_step, ih hs]
    · have he : s = t + 1 := by omega
      subst s
      exact levelFourReduce_self _ _

private noncomputable def firstLevelFourGen (i : LevelFourIndex I) : LevelFour I 1 :=
  Classical.choose (filtrationDigit_surjective 2 1 (by decide) (Module.finBasis (ZMod 2) (TraceZero I) i))

/-- Fix a lift of the same trace-zero coordinate at every level,
choosing each lift above its predecessor. -/
noncomputable def levelFourGen (i : LevelFourIndex I) : (t : ℕ) → LevelFour I t
  | 0 => 1
  | t + 1 => liftLevelFour I (firstLevelFourGen I i) t

theorem levelFourGen_reduce (i : LevelFourIndex I) {s t : ℕ} (h : s ≤ t) :
    levelFourReduce s t h (levelFourGen I i t) = levelFourGen I i s := by
  cases s with
  | zero => exact levelFour_zero_eq_one _
  | succ s =>
    cases t with
    | zero => omega
    | succ t => exact liftLevelFour_reduce I _ (Nat.le_of_succ_le_succ h)

theorem levelFourGen_digit (i : LevelFourIndex I) (t : ℕ) :
    filtrationDigit (t + 2) 1 (by omega) (levelFourGen I i (t + 1)) =
      Module.finBasis (ZMod 2) (TraceZero I) i := by
  have hgen := levelFourGen_reduce I i (show 1 ≤ t + 1 by omega)
  change levelFourReduce 1 (t + 1) _ (levelFourGen I i (t + 1)) = firstLevelFourGen I i at hgen
  change ((traceZeroLayerEquiv I 1).symm
    (levelFourReduce 1 (t + 1) (Nat.le_add_left 1 t) (levelFourGen I i (t + 1)))).toAdd = _
  rw [hgen]
  have hd := Classical.choose_spec
    (filtrationDigit_surjective 2 1 (by decide) (Module.finBasis (ZMod 2) (TraceZero I) i))
  change ((traceZeroLayerEquiv I 1).symm (levelFourReduce 1 1 le_rfl (firstLevelFourGen I i))).toAdd = _ at hd
  rwa [levelFourReduce_self] at hd

end Generators

end QLDPCEncoding.CongruenceSeed
