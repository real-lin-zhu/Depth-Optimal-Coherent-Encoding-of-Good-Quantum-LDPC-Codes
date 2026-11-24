import QLDPCEncoding.GridCode
import QLDPCEncoding.Initialization

/-!
# Coherent encoder on the physical face register

The fixed-site initializer and the inverse normalizer compose to an
isometry on arbitrary logical states. Its codomain is the face block.
-/

namespace QLDPCEncoding.SeparatedEndpoints

open QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

local instance {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) :=
  Fintype.ofFinite _

variable (L : SeparatedEndpoints A G) (R : SeparatedEndpoints B G)

abbrev xFixed : Set (Face A B G) :=
  xSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)

abbrev zFixed : Set (Face A B G) :=
  zSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)

def encode : Qubit.QubitRegister (FreeSites (xFixed L R) (zFixed L R)) →ₗᵢ[ℂ]
    Qubit.QubitRegister (Face A B G) :=
  (coherent (normalizer L R).toEquiv).symm.toLinearIsometry.comp
    (prepareCoordinates (xFixed L R) (zFixed L R))

theorem encode_mem_native (h : CrossCommute L R)
    (ψ : Qubit.QubitRegister (FreeSites (xFixed L R) (zFixed L R))) :
    encode L R ψ ∈ (nativeCode L R h).carrier := by
  apply (coherent_normal_form L R h _).2
  have he : coherent (normalizer L R).toEquiv (encode L R ψ) =
      prepareCoordinates (xFixed L R) (zFixed L R) ψ := by
    exact (coherent (normalizer L R).toEquiv).apply_symm_apply _
  rw [he]
  exact prepareCoordinates_fixed (xFixed L R) (zFixed L R)
    (sites_disjoint _ _ _ _ L.disjoint R.disjoint) ψ

/-- The isometry's image is precisely the native signed code space. -/
theorem encode_range (h : CrossCommute L R) :
    LinearMap.range (encode L R).toLinearMap = (nativeCode L R h).carrier := by
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    exact encode_mem_native L R h ψ
  · intro hφ
    let u := coherent (normalizer L R).toEquiv φ
    have hd : Disjoint (xFixed L R) (zFixed L R) :=
      sites_disjoint _ _ _ _ L.disjoint R.disjoint
    have hu : u ∈ LinearMap.range (prepareCoordinates (xFixed L R) (zFixed L R)).toLinearMap := by
      rw [prepareCoordinates_range _ _ hd, mem_css_iff]
      exact (coherent_normal_form L R h φ).1 hφ
    rcases hu with ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    change (coherent (normalizer L R).toEquiv).symm
      (prepareCoordinates (xFixed L R) (zFixed L R) ψ) = φ
    rw [show prepareCoordinates (xFixed L R) (zFixed L R) ψ = u from hψ]
    exact (coherent (normalizer L R).toEquiv).symm_apply_apply φ

end

end QLDPCEncoding.SeparatedEndpoints
