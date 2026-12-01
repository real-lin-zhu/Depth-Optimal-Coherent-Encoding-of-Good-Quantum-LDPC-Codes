import QLDPCEncoding.RegularCosetSection
import QLDPCEncoding.CongruenceMatrixApproximation
import QLDPCEncoding.ImageRecursion

/-!
# Compatible coset coordinates for congruence seeds

The coset labels of the level-four subgroup are the fixed seed modulo
four. Choose each representative by lifting its previous reduction.
The finite expansions of a compatible family then define one matrix
over the completed level-four algebra.
-/

namespace QLDPCEncoding.CongruenceSeed

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reduce among the seed quotients starting at the modulus four. -/
abbrev seedTowerReduce (s t : ℕ) (h : s ≤ t) : Group I (t + 1) →* Group I (s + 1) :=
  reduceGroup (s + 1) (t + 1) (Nat.succ_le_succ h)

@[simp] theorem seedTowerReduce_self (t : ℕ) (g : Group I (t + 1)) :
    seedTowerReduce t t le_rfl g = g :=
  Subtype.ext (Subtype.ext (Matrix.ext fun i j => reduceLevel_self (t + 1) (g.1.1 i j)))

theorem seedTowerReduce_apply_trans (s u t : ℕ) (hs : s ≤ u) (hu : u ≤ t) (g : Group I (t + 1)) :
    seedTowerReduce s u hs (seedTowerReduce u t hu g) = seedTowerReduce s t (hs.trans hu) g :=
  reduceGroup_apply_trans (s + 1) (u + 1) (t + 1) (Nat.succ_le_succ hs) (Nat.succ_le_succ hu) g

/-- Reduce the group labels of a seed group-algebra word. -/
def seedTowerAlgebraReduce (s t : ℕ) (h : s ≤ t) :
    MonoidAlgebra Bit (Group I (t + 1)) →ₐ[Bit] MonoidAlgebra Bit (Group I (s + 1)) :=
  MonoidAlgebra.mapDomainAlgHom Bit Bit (seedTowerReduce s t h)

@[simp] theorem seedTowerAlgebraReduce_of {s t : ℕ} (h : s ≤ t) (g : Group I (t + 1)) :
    seedTowerAlgebraReduce s t h (MonoidAlgebra.of Bit (Group I (t + 1)) g) =
      MonoidAlgebra.of Bit (Group I (s + 1)) (seedTowerReduce s t h g) :=
  MonoidAlgebra.mapDomain_single

section Representatives

variable [Nonempty I]

/-- Choose compatible representatives of a fixed coset modulo four. -/
def seedCosetRepresentative (q : Group I 1) : (t : ℕ) → Group I (t + 1)
  | 0 => q
  | t + 1 => Classical.choose (reduceGroup_surjective (t + 1) (t + 2)
      (Nat.le_succ (t + 1)) (seedCosetRepresentative q t))

private theorem seedCosetRepresentative_step (q : Group I 1) (t : ℕ) :
    seedTowerReduce t (t + 1) (Nat.le_succ t) (seedCosetRepresentative q (t + 1)) =
      seedCosetRepresentative q t :=
  Classical.choose_spec (reduceGroup_surjective _ _ _ _)

theorem seedCosetRepresentative_reduce (q : Group I 1) {s t : ℕ} (h : s ≤ t) :
    seedTowerReduce s t h (seedCosetRepresentative q t) = seedCosetRepresentative q s := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero h
    subst s
    exact seedTowerReduce_self _ _
  | succ t ih =>
    by_cases hs : s ≤ t
    · rw [← seedTowerReduce_apply_trans s t (t + 1) hs (Nat.le_succ t),
        seedCosetRepresentative_step, ih hs]
    · have he : s = t + 1 := by omega
      subst s
      exact seedTowerReduce_self _ _

/-- Use the seed modulo four as the coset index of the level-four kernel. -/
def seedCosetSection (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (t : ℕ) :
    CosetSection (LevelFour I t) (Group I 1) where
  project := seedTowerReduce 0 t (Nat.zero_le t)
  representative q := seedCosetRepresentative q t
  project_representative q := seedCosetRepresentative_reduce q (Nat.zero_le t)
  mem_iff_project_eq_one g := by
    change g ∈ filtration I (t + 1) 1 ↔ reduceGroup 1 (t + 1) (Nat.le_add_left 1 t) g = 1
    exact Iff.of_eq (congrArg (fun E : Subgroup (Group I (t + 1)) => g ∈ E)
      (filtration_eq_ker (Nat.le_add_left 1 t)))

local instance : Fintype (Group I 1) := Fintype.ofFinite _
local instance : DecidableEq (Group I 1) := Classical.decEq _

theorem seedCosetExpansion_reduce {J : Type*} [Fintype J] [DecidableEq J]
    {s t : ℕ} (h : s ≤ t) (K : Matrix J J (MonoidAlgebra Bit (Group I (t + 1)))) :
    ((seedCosetSection I t).expand K).map (levelFourAlgebraReduce s t h) =
      (seedCosetSection I s).expand (K.map (seedTowerAlgebraReduce s t h)) := by
  exact (seedCosetSection I t).expand_natural (seedCosetSection I s)
    (seedTowerReduce s t h) (levelFourReduce s t h)
    (seedTowerReduce_apply_trans 0 s t (Nat.zero_le s) h)
    (fun q => seedCosetRepresentative_reduce q h) (fun _ => rfl) K

end Representatives

section Completion

variable (N : ℕ) {J : Type*} [Fintype J] [DecidableEq J]

abbrev SeedCosetIndex := J × Group (Fin (N + 1)) 1

abbrev SeedTowerMatrix (t : ℕ) := Matrix J J (MonoidAlgebra Bit (Group (Fin (N + 1)) (t + 1)))

local instance : Fintype (Group (Fin (N + 1)) 1) := Fintype.ofFinite _
local instance : DecidableEq (Group (Fin (N + 1)) 1) := Classical.decEq _

variable (K : ∀ t, SeedTowerMatrix (J := J) N t)
  (hK : ∀ s t (h : s ≤ t), (K t).map (seedTowerAlgebraReduce s t h) = K s)

/-- Assemble the expanded action of a compatible seed family as one
matrix over the completed subgroup algebra. -/
def completedSeedExpansion :
    Matrix (SeedCosetIndex (J := J) N) (SeedCosetIndex (J := J) N) (LevelFourCompletion N) :=
  fun i j => ⟨fun t => (seedCosetSection (Fin (N + 1)) t).expand (K t) i j, by
    intro s t h
    have he := seedCosetExpansion_reduce h (K t)
    rw [hK s t h] at he
    exact congrFun (congrFun he i) j⟩

@[simp] theorem completedSeedExpansion_project (t : ℕ) :
    (completedSeedExpansion N K hK).map (levelFourAlgebraProject (Fin (N + 1)) t) =
      (seedCosetSection (Fin (N + 1)) t).expand (K t) := rfl

theorem completedSeedExpansion_project_pow (t j : ℕ) :
    (completedSeedExpansion N K hK ^ j).map (levelFourAlgebraProject (Fin (N + 1)) t) =
      (seedCosetSection (Fin (N + 1)) t).expand (K t ^ j) := by
  let e : Matrix (SeedCosetIndex (J := J) N) (SeedCosetIndex (J := J) N) (LevelFourCompletion N) →+*
      Matrix (SeedCosetIndex (J := J) N) (SeedCosetIndex (J := J) N)
        (MonoidAlgebra Bit (LevelFour (Fin (N + 1)) t)) :=
    (levelFourAlgebraProject (Fin (N + 1)) t).toRingHom.mapMatrix
  change e (completedSeedExpansion N K hK ^ j) = _
  rw [map_pow, show e (completedSeedExpansion N K hK) =
    (seedCosetSection (Fin (N + 1)) t).expand (K t) from completedSeedExpansion_project N K hK t, map_pow]

theorem completedSeedExpansion_imageRank (t j : ℕ) :
    levelFourMatrixRank t (completedSeedExpansion N K hK ^ j) =
      imageRank (regularLine (K t)) j := by
  unfold levelFourMatrixRank
  rw [completedSeedExpansion_project_pow N K hK t j, matrixRegularRank_eq_regularLine,
    (seedCosetSection (Fin (N + 1)) t).expand_rank]
  change Module.finrank Bit (regularLineHom (K t ^ j)).range =
    Module.finrank Bit ((regularLine (K t)) ^ j).range
  exact congrArg (fun L => Module.finrank Bit L.range) (map_pow regularLineHom (K t) j)

theorem completedSeedExpansion_seed_pow_eq_zero {j : ℕ}
    (h : completedSeedExpansion N K hK ^ j = 0) (t : ℕ) : K t ^ j = 0 := by
  let C := seedCosetSection (Fin (N + 1)) t
  apply C.expand_injective
  have he := completedSeedExpansion_project_pow N K hK t j
  rw [h, Matrix.map_zero _ (map_zero (levelFourAlgebraProject (Fin (N + 1)) t))] at he
  rw [map_zero]
  exact he.symm

include hK in
/-- If no fixed power vanishes throughout a compatible seed tower, the
finite regular actions satisfy the two consecutive-power estimates. -/
theorem exists_seed_fixed_power_rank_bounds (hN : 0 < N)
    (hNonNil : ∀ j : ℕ, ∃ t, K t ^ j ≠ 0) :
    ∃ a A B T : ℕ, 0 < A ∧ 0 < B ∧ ∀ t ≥ T,
      Nat.card (Group (Fin (N + 1)) (t + 1)) ≤ A * imageRank (regularLine (K t)) a ∧
        imageRank (regularLine (K t)) a - imageRank (regularLine (K t)) (a + 1) ≤
          B * (2 ^ (t + 1)) ^ (((N + 1) ^ 2 - 1) - 1) := by
  let f := Fintype.equivFin (SeedCosetIndex (J := J) N)
  let e := Matrix.reindexRingEquiv (LevelFourCompletion N) f
  let M := completedSeedExpansion N K hK
  have hM (j : ℕ) : e M ^ j ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := hNonNil j
    apply ht
    apply completedSeedExpansion_seed_pow_eq_zero N K hK _ t
    apply e.injective
    rw [map_pow, h, map_zero]
  have hrank (t j : ℕ) : levelFourMatrixRank t (e M ^ j) = imageRank (regularLine (K t)) j := by
    rw [← map_pow]
    exact (levelFourMatrixRank_reindex t f f (M ^ j)).trans
      (completedSeedExpansion_imageRank N K hK t j)
  obtain ⟨a, B, T, hB, hBound⟩ := exists_levelFour_fixed_power_rank_bounds hN (e M) hM
  let b := (N + 1) ^ 2 - 1
  refine ⟨a, 2 ^ b * 2, B, T, by positivity, hB, fun t ht => ?_⟩
  obtain ⟨hstart, hdrop⟩ := hBound t ht
  rw [hrank t a] at hstart
  rw [hrank t a, hrank t (a + 1)] at hdrop
  have hcard : Nat.card (Group (Fin (N + 1)) (t + 1)) = 2 ^ b * (2 ^ t) ^ b := by
    rw [card_group_fin_succ]
    change 2 ^ (b * (t + 1)) = 2 ^ b * (2 ^ t) ^ b
    rw [Nat.mul_succ, pow_add, Nat.mul_comm b t, pow_mul, Nat.mul_comm]
  constructor
  · rw [hcard, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hstart
  · exact hdrop.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ t)) _))

end Completion

end

end QLDPCEncoding.CongruenceSeed
