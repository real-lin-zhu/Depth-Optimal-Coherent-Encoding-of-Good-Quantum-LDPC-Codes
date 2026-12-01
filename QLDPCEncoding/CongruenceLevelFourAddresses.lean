import QLDPCEncoding.CongruenceLevelFour

/-!
# Ordered power coordinates of the level-four kernels

A fixed generator for each trace-zero basis position gives an ordered
power address. When lifting an address to the next level, the new high
digits lie in the central last layer. Reducing an address simply
truncates its exponents.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

abbrev LevelFourExponents (t : ℕ) := LevelFourIndex I → Fin (2 ^ t)

/-- Multiply the coordinate powers in the fixed order of the trace-zero
basis. -/
def levelFourAddress (t : ℕ) (e : LevelFourExponents I t) : LevelFour I t :=
  (List.ofFn fun i => levelFourGen I i t ^ (e i).val).prod

/-- Keep the low `s` bits of each exponent. -/
def truncateLevelFourExponents (s : ℕ) {t : ℕ} (e : LevelFourExponents I t) :
    LevelFourExponents I s :=
  fun i => ⟨(e i).val % 2 ^ s, Nat.mod_lt _ (by positivity)⟩

omit [Nonempty I] in
private theorem levelFour_pow_mod {t : ℕ} (g : LevelFour I t) (a : ℕ) :
    g ^ (a % 2 ^ t) = g ^ a := calc
  _ = g ^ (a % 2 ^ t) * (g ^ (2 ^ t : ℕ)) ^ (a / 2 ^ t) := by
    rw [levelFour_pow_card_coordinate, one_pow, mul_one]
  _ = g ^ (a % 2 ^ t + 2 ^ t * (a / 2 ^ t)) := by
    rw [pow_add g (a % 2 ^ t), pow_mul g (2 ^ t) (a / 2 ^ t)]
  _ = _ := congrArg (g ^ ·) (Nat.mod_add_div a (2 ^ t))

theorem levelFourAddress_reduce {s t : ℕ} (h : s ≤ t) (e : LevelFourExponents I t) :
    levelFourReduce s t h (levelFourAddress I t e) =
      levelFourAddress I s (truncateLevelFourExponents I s e) := by
  simp only [levelFourAddress, map_list_prod, List.map_ofFn, Function.comp_def, map_pow,
    levelFourGen_reduce]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact (levelFour_pow_mod I (levelFourGen I i s) (e i).val).symm

omit [Nonempty I] in
private theorem lastLayerDigit_injective (t : ℕ) :
    Function.Injective (filtrationDigit (I := I) (t + 2) (t + 1) (by omega)) := by
  intro x y h
  let f := filtrationDigitHom (I := I) (t + 2) (t + 1) (by omega)
  have hxy : f x = f y := h
  have hzero : f (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hm := (filtrationDigit_eq_zero_iff (t + 2) (t + 1) (by omega) (x * y⁻¹)).mp hzero
  change x.1 * y.1⁻¹ ∈ filtration I (t + 2) (t + 2) at hm
  rw [filtration_last, Subgroup.mem_bot] at hm
  exact Subtype.ext (mul_inv_eq_one.mp hm)

omit [Nonempty I] in
private theorem filtrationDigit_list_prod {t s : ℕ} (h : s < t) (xs : List (filtration I t s)) :
    filtrationDigit t s h xs.prod = (xs.map (filtrationDigit t s h)).sum := by
  let f := filtrationDigitHom (I := I) t s h
  change (f xs.prod).toAdd = (xs.map fun x => (f x).toAdd).sum
  induction xs with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.sum_nil, map_one]
    rfl
  | cons x xs ih =>
    rw [List.prod_cons, map_mul, List.map_cons, List.sum_cons]
    change (f x).toAdd + (f xs.prod).toAdd = (f x).toAdd + _
    rw [ih]

omit [Nonempty I] in
private theorem filtrationDigit_pow {t s : ℕ} (h : s < t) (x : filtration I t s) (n : ℕ) :
    filtrationDigit t s h (x ^ n) = n • filtrationDigit t s h x := by
  change (filtrationDigitHom t s h (x ^ n)).toAdd = _
  rw [map_pow]
  rfl

private theorem lastLayer_eq_power_product (t : ℕ) (x : filtration I (t + 2) (t + 1)) :
    ∃ bits : LevelFourIndex I → ZMod 2,
      (List.ofFn fun i => (levelFourPowInLayer (levelFourGen I i (t + 1)) t) ^ (bits i).val).prod = x := by
  let basis := Module.finBasis (ZMod 2) (TraceZero I)
  let v := filtrationDigit (t + 2) (t + 1) (by omega) x
  refine ⟨fun i => basis.repr v i, lastLayerDigit_injective I t ?_⟩
  rw [filtrationDigit_list_prod, List.map_ofFn, List.sum_ofFn]
  have hd (i : LevelFourIndex I) :
      filtrationDigit (t + 2) (t + 1) (by omega)
        (levelFourPowInLayer (levelFourGen I i (t + 1)) t) = basis i :=
    (levelFourPowInLayer_digit (Nat.lt_succ_self t) _).trans (levelFourGen_digit I i t)
  simp only [Function.comp_def, filtrationDigit_pow, hd]
  calc
    _ = ∑ i, basis.repr v i • basis i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]
    _ = _ := basis.sum_repr v

private theorem List.prod_map_mul_of_commute {S G : Type*} [Monoid G] (low high : S → G)
    (h : ∀ i j, Commute (high i) (low j)) (xs : List S) :
    (xs.map fun i => low i * high i).prod = (xs.map low).prod * (xs.map high).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hc : Commute (high i) (xs.map low).prod :=
      Commute.list_prod_right _ _ (fun g hg => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
        exact h i j)
    calc
      _ = low i * ((high i * (xs.map low).prod) * (xs.map high).prod) := by
        simp only [mul_assoc]
      _ = _ := by rw [hc.eq]; simp only [mul_assoc]

private theorem levelFourAddress_add_top_digits {t : ℕ} (e : LevelFourExponents I (t + 1))
    (bits : LevelFourIndex I → ZMod 2) :
    (List.ofFn fun i => levelFourGen I i (t + 1) ^ ((e i).val + 2 ^ t * (bits i).val)).prod =
      levelFourAddress I (t + 1) e *
        (List.ofFn fun i => levelFourGen I i (t + 1) ^ (2 ^ t * (bits i).val)).prod := by
  let low := fun i => levelFourGen I i (t + 1) ^ (e i).val
  let high := fun i => levelFourGen I i (t + 1) ^ (2 ^ t * (bits i).val)
  have hc (i j : LevelFourIndex I) : Commute (high i) (low j) := by
    show high i * low j = low j * high i
    apply Subtype.ext
    have h := (levelFour_last_commute (levelFourGen I j (t + 1))
      (levelFourPowInLayer (levelFourGen I i (t + 1)) t)).symm
    change (levelFourGen I i (t + 1)).1 ^ (2 ^ t * (bits i).val) *
        (levelFourGen I j (t + 1)).1 ^ (e j).val =
      (levelFourGen I j (t + 1)).1 ^ (e j).val *
        (levelFourGen I i (t + 1)).1 ^ (2 ^ t * (bits i).val)
    rw [pow_mul]
    exact (h.pow_pow (bits i).val (e j).val).eq
  simpa only [levelFourAddress, low, high, pow_add, List.map_ofFn, Function.comp_def] using
    List.prod_map_mul_of_commute low high hc (List.ofFn (fun i : LevelFourIndex I => i))

/-- The chosen coordinate powers cover the full kernel at every
level. The induction lifts one digit per basis position. -/
theorem levelFourAddress_surjective (t : ℕ) : Function.Surjective (levelFourAddress I t) := by
  induction t with
  | zero =>
    intro x
    refine ⟨fun _ => ⟨0, by decide⟩, ?_⟩
    exact (levelFour_zero_eq_one _).trans (levelFour_zero_eq_one x).symm
  | succ t ih =>
    intro x
    let red := levelFourReduce (I := I) t (t + 1) (Nat.le_succ t)
    obtain ⟨e, he⟩ := ih (red x)
    let low : LevelFourExponents I (t + 1) :=
      fun i => (e i).castLE (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ t))
    have hlow : truncateLevelFourExponents I t low = e := by
      funext i
      exact Fin.ext (Nat.mod_eq_of_lt (e i).isLt)
    let p := levelFourAddress I (t + 1) low
    have hp : red p = red x := (levelFourAddress_reduce I (Nat.le_succ t) low).trans (hlow ▸ he)
    have hpull : red (p⁻¹ * x) = 1 := by rw [map_mul, map_inv, hp, inv_mul_cancel]
    let k : filtration I (t + 2) (t + 1) :=
      ⟨(p⁻¹ * x).1, (levelFourReduce_eq_one_iff t (t + 1) (Nat.le_succ t) (p⁻¹ * x)).mp hpull⟩
    obtain ⟨bits, hbits⟩ := lastLayer_eq_power_product I t k
    let includeLast : filtration I (t + 2) (t + 1) →* LevelFour I (t + 1) :=
      Subgroup.inclusion (filtration_antitone (by omega : 1 ≤ t + 1))
    have hpow (i : LevelFourIndex I) :
        includeLast ((levelFourPowInLayer (levelFourGen I i (t + 1)) t) ^ (bits i).val) =
          levelFourGen I i (t + 1) ^ (2 ^ t * (bits i).val) := by
      apply Subtype.ext
      change ((levelFourGen I i (t + 1)).1 ^ (2 ^ t : ℕ)) ^ (bits i).val =
        (levelFourGen I i (t + 1)).1 ^ (2 ^ t * (bits i).val)
      exact (pow_mul _ _ _).symm
    have hk : (List.ofFn fun i => levelFourGen I i (t + 1) ^ (2 ^ t * (bits i).val)).prod =
        p⁻¹ * x := by
      have hlast : includeLast k = p⁻¹ * x := Subtype.ext rfl
      simpa only [map_list_prod, List.map_ofFn, Function.comp_def, hpow, hlast] using
        congrArg includeLast hbits
    let full : LevelFourExponents I (t + 1) := fun i => ⟨(low i).val + 2 ^ t * (bits i).val, by
      have hbit : (bits i).val ≤ 1 := Nat.le_of_lt_succ ((bits i).val_lt)
      have hhigh : 2 ^ t * (bits i).val ≤ 2 ^ t :=
        (Nat.mul_le_mul_left _ hbit).trans_eq (Nat.mul_one _)
      have hs : (low i).val < 2 ^ t := (e i).isLt
      exact (show (low i).val + 2 ^ t * (bits i).val < 2 ^ t * 2 by omega).trans_eq
        (pow_succ (2 : ℕ) t).symm⟩
    refine ⟨full, ?_⟩
    change (List.ofFn fun i => levelFourGen I i (t + 1) ^
      ((low i).val + 2 ^ t * (bits i).val)).prod = x
    rw [levelFourAddress_add_top_digits I low bits, hk]
    change p * (p⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem levelFourAddress_bijective (N t : ℕ) : Function.Bijective (levelFourAddress (Fin (N + 1)) t) := by
  classical
  let _ : Fintype (LevelFour (Fin (N + 1)) t) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨levelFourAddress_surjective _ _, ?_⟩
  rw [← Nat.card_eq_fintype_card (α := LevelFour (Fin (N + 1)) t), card_levelFour]
  simp only [LevelFourExponents, LevelFourIndex, Fintype.card_fun, Fintype.card_fin,
    finrank_traceZero, ← pow_mul, Nat.mul_comm]

end

end QLDPCEncoding.CongruenceSeed
