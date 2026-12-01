import QLDPCEncoding.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Binary core reductions

The sparse interface uses the selected submatrix inside the next
equation. Matched-coordinate elimination uses a Schur complement after
an identity block has been selected.
-/

namespace QLDPCEncoding

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module Bit V]
  [AddCommGroup W] [Module Bit W] [Module.Finite Bit W]

/-- The inverse uses only one solve with the smaller core. -/
theorem core_inverse_update (M : V ≃ₗ[Bit] V) (B : W ≃ₗ[Bit] W)
    (U : W →ₗ[Bit] V) (L : V →ₗ[Bit] W) (hU : Function.Injective U)
    (hM : ∀ x, M x = x + U (B.symm (L x))) :
    ∃ H : W ≃ₗ[Bit] W,
      (∀ y, H y = B y + L (U y)) ∧
        ∀ x, M.symm x = x + U (H.symm (L x)) := by
  let core : Module.End Bit W := B.toLinearMap + L.comp U
  have hMu (y : W) : M (U y) = U (B.symm (core y)) := by
    rw [hM]
    simp [core, map_add]
  have hinj : Function.Injective core := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    have hz : M (U y) = 0 := by
      rw [hMu, LinearMap.mem_ker.mp hy, map_zero, map_zero]
    exact hU (M.injective (by simpa only [map_zero] using hz))
  let H := LinearEquiv.ofBijective core ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  refine ⟨H, fun _ => rfl, ?_⟩
  intro x
  let y := H.symm (L x)
  have hy : B y + L (U y) = L x := H.apply_symm_apply _
  have hy' : L x + L (U y) = B y := by
    rw [← hy, add_assoc, binary_add_self, add_zero]
  apply M.injective
  rw [M.apply_symm_apply, hM, map_add L, hy', B.symm_apply_apply, add_assoc,
    binary_add_self, add_zero]

variable [Module.Finite Bit V]

/-- The sparse-interface formula from a full-sized invertible minor.
`U` selects columns and `R` selects rows. -/
theorem sparse_core_of_minor (M : V ≃ₗ[Bit] V) (K : Module.End Bit V)
    (U : W →ₗ[Bit] V) (R : V →ₗ[Bit] W) (B : W ≃ₗ[Bit] W)
    (hM : ∀ x, M x = x + K x)
    (hB : ∀ y, B y = R (U y))
    (hU : LinearMap.range U ≤ LinearMap.range K)
    (hrank : Module.finrank Bit (LinearMap.range K) = Module.finrank Bit W) :
    ∃ H : W ≃ₗ[Bit] W,
      (∀ y, H y = B y + R (K (U y))) ∧
        ∀ x, M.symm x = x + U (H.symm (R (K x))) := by
  have hinj : Function.Injective U := by
    intro y z h
    apply B.injective
    rw [hB, hB, h]
  have hspan : LinearMap.range U = LinearMap.range K :=
    Submodule.eq_of_le_of_finrank_le hU
      (by rw [LinearMap.finrank_range_of_inj hinj, hrank])
  have hfactor (x : V) : K x = U (B.symm (R (K x))) := by
    have hk : K x ∈ LinearMap.range U := hspan.symm ▸ LinearMap.mem_range_self K x
    obtain ⟨y, hy⟩ := hk
    rw [← hy, ← hB, B.symm_apply_apply]
  exact core_inverse_update M B U (R.comp K) hinj (fun x => by
    rw [hM, hfactor]
    rfl)

end

section Schur

variable {V W : Type*} [AddCommGroup V] [Module Bit V]
  [AddCommGroup W] [Module Bit W]

def blockWithIdentity (F : W →ₗ[Bit] V) (G : V →ₗ[Bit] W) (D : Module.End Bit W) :
    Module.End Bit (V × W) :=
  (LinearMap.id.coprod F).prod (G.coprod D)

def schurCore (F : W →ₗ[Bit] V) (G : V →ₗ[Bit] W) (D : Module.End Bit W) :
    Module.End Bit W :=
  D + G.comp F

theorem schurCore_bijective (F : W →ₗ[Bit] V) (G : V →ₗ[Bit] W)
    (D : Module.End Bit W) (h : Function.Bijective (blockWithIdentity F G D)) :
    Function.Bijective (schurCore F G D) := by
  constructor
  · intro y z hEq
    have he : blockWithIdentity F G D (F y, y) = blockWithIdentity F G D (F z, z) := by
      simp [blockWithIdentity, binary_add_self, ← add_comm (D y) (G (F y)),
        ← add_comm (D z) (G (F z))]
      exact hEq
    exact congrArg Prod.snd (h.injective he)
  · intro r
    rcases h.surjective (0, r) with ⟨⟨x, y⟩, hxy⟩
    change (x + F y, G x + D y) = (0, r) at hxy
    have he := congrArg Prod.fst hxy
    have hx : x = F y := by
      change x + F y = 0 at he
      simpa [add_assoc, binary_add_self] using congrArg (· + F y) he
    exact ⟨y, by simpa [schurCore, hx, add_comm] using congrArg Prod.snd hxy⟩

/-- The Schur solve in the matched coordinates. -/
theorem schur_solve (F : W →ₗ[Bit] V) (G : V →ₗ[Bit] W) (D : Module.End Bit W)
    (H : W ≃ₗ[Bit] W) (hH : ∀ y, H y = schurCore F G D y)
    (x : V × W) :
    let y := H.symm (x.2 + G x.1)
    blockWithIdentity F G D (x.1 + F y, y) = x := by
  let y := H.symm (x.2 + G x.1)
  change (x.1 + F y + F y, G (x.1 + F y) + D y) = x
  have hy : D y + G (F y) = x.2 + G x.1 := (hH y).symm.trans (H.apply_symm_apply _)
  apply Prod.ext
  · simp [add_assoc, binary_add_self]
  · change G (x.1 + F y) + D y = x.2
    rw [map_add]
    rw [add_assoc, add_comm (G (F y)), hy, add_left_comm, binary_add_self, add_zero]

end Schur

end QLDPCEncoding
