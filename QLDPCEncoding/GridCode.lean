import QLDPCEncoding.CSS

/-!
# Normal form of the two-direction endpoint code

An endpoint pair retains its physical line labels. The pivot identification
uses the syndrome labels of each endpoint. The cross-direction identities
are the commutation conditions of Proposition 2.2.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B]

structure SeparatedEndpoints (A G : Type) [DecidableEq A] where
  pivot : Bool → Finset A
  disjoint : Disjoint (pivot false) (pivot true)
  endpoint : (i : Bool) → (Line A G →ₗ[Bit] Line (pivot i) G)
  changeOfBasis : Line A G ≃ₗ[Bit] Line A G
  separates : ∀ i, (endpoint i).comp changeOfBasis.toLinearMap = selectLine (pivot i)

namespace SeparatedEndpoints

variable (L : SeparatedEndpoints A G) (R : SeparatedEndpoints B G)

def xSpace : Submodule Bit (Bits (Face A B G)) :=
  xTerm (L.endpoint false) (R.endpoint false) ⊔ xTerm (L.endpoint true) (R.endpoint true)

def zSpace : Submodule Bit (Bits (Face A B G)) :=
  zTerm (L.endpoint true) (R.endpoint false) ⊔ zTerm (L.endpoint false) (R.endpoint true)

def normalizer : Bits (Face A B G) ≃ₗ[Bit] Bits (Face A B G) :=
  normalizeGrid L.changeOfBasis R.changeOfBasis

structure CrossCommute : Prop where
  x (i : Bool) : (rightLine R.changeOfBasis.symm.toLinearMap).comp
      (leftLine (transpose (L.endpoint i))) =
    (leftLine (transpose (L.endpoint i))).comp (rightLine R.changeOfBasis.symm.toLinearMap)
  z (i : Bool) : (leftLine L.changeOfBasis.symm.toLinearMap).comp
      (rightLine (transpose (R.endpoint i))) =
    (rightLine (transpose (R.endpoint i))).comp (leftLine L.changeOfBasis.symm.toLinearMap)
  changes : (leftLine L.changeOfBasis.symm.toLinearMap).comp
      (rightLine (transpose R.changeOfBasis.toLinearMap)) =
    (rightLine (transpose R.changeOfBasis.toLinearMap)).comp (leftLine L.changeOfBasis.symm.toLinearMap)

theorem normalizes_x (h : CrossCommute L R) :
    (xSpace L R).map (normalizer L R).toLinearMap =
      supportedOn (xSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)) := by
  rw [xSpace, Submodule.map_sup, normalizer,
    transport_xTerm _ _ _ _ (h.x false), transport_xTerm _ _ _ _ (h.x true)]
  simp only [L.separates, R.separates, xTerm_rectangle, supportedOn_sup]
  rfl

theorem normalizes_z (h : CrossCommute L R) :
    (zSpace L R).map (transpose (normalizer L R).symm.toLinearMap) =
      supportedOn (zSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)) := by
  rw [zSpace, Submodule.map_sup, normalizer,
    transport_zTerm _ _ _ _ h.changes (h.z false), transport_zTerm _ _ _ _ h.changes (h.z true)]
  simp only [L.separates, R.separates, zTerm_rectangle, supportedOn_sup]
  rfl

theorem native_checks_orthogonal (h : CrossCommute L R) :
    zSpace L R ≤ (LinearCode.dual (⟨xSpace L R⟩ : LinearCode Bit (Face A B G))).carrier := by
  classical
  intro z hz
  apply (LinearCode.mem_dual _ _).2
  intro x hx
  let P := normalizer L R
  have hx' : P x ∈ supportedOn (xSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)) := by
    rw [← normalizes_x L R h]
    exact ⟨x, hx, rfl⟩
  have hz' : transpose P.symm.toLinearMap z ∈
      supportedOn (zSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)) := by
    rw [← normalizes_z L R h]
    exact ⟨z, hz, rfl⟩
  have he := supported_checks_dual_le
    (sites_disjoint _ _ _ _ L.disjoint R.disjoint) hz'
  have he' := (LinearCode.mem_dual _ _).mp he _ hx'
  change wordPairing (transpose P.symm.toLinearMap z) (P x) = 0 at he'
  rwa [wordPairing_wordLinearMapTranspose, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he'

variable [DecidableEq G]

/-- The manuscript's signed code formed from the original endpoint terms. -/
def nativeCode (h : CrossCommute L R) : QuantumCode (Qubit.QubitRegister (Face A B G)) :=
  binaryCSSQuantumCodeOfDualLe ⟨xSpace L R⟩ ⟨zSpace L R⟩ (native_checks_orthogonal L R h)

/-- The shared-address binary map transports the entire signed native
code to the coordinate-initialized code. Its inverse encodes that space. -/
theorem coherent_normal_form (h : CrossCommute L R)
    (ψ : Qubit.QubitRegister (Face A B G)) :
    ψ ∈ (nativeCode L R h).carrier ↔
    (∀ x ∈ supportedOn (xSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)),
        toQubitOperator (cssXCheck x) (coherent (normalizer L R).toEquiv ψ) =
          coherent (normalizer L R).toEquiv ψ) ∧
      (∀ z ∈ supportedOn (zSites (L.pivot false) (L.pivot true) (R.pivot false) (R.pivot true)),
        toQubitOperator (cssZCheck z) (coherent (normalizer L R).toEquiv ψ) =
          coherent (normalizer L R).toEquiv ψ) := by
  have he := (coherent_css_iff (normalizer L R) ⟨xSpace L R⟩ ⟨zSpace L R⟩
    (native_checks_orthogonal L R h) ψ).symm
  rw [mem_css_iff (xImage (normalizer L R) ⟨xSpace L R⟩)
    (zImage (normalizer L R) ⟨zSpace L R⟩)] at he
  simpa [nativeCode, xImage, zImage, normalizes_x L R h, normalizes_z L R h] using he

end SeparatedEndpoints

end

end QLDPCEncoding
