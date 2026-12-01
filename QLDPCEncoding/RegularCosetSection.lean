import QLDPCEncoding.RegularLineProjection

/-!
# Regular actions with prescribed coset representatives

A group homomorphism with a chosen section indexes the subgroup-algebra
coordinates by its target. The expanded regular action is compatible
with homomorphisms that preserve the section. This permits the same
coset indices and compatible representatives at every congruence level.
-/

namespace QLDPCEncoding

noncomputable section

/-- Representatives for the fibers of a group homomorphism with kernel
`E`. The representative function need only be a section as a function. -/
structure CosetSection {G : Type*} [Group G] (E : Subgroup G) (Q : Type*) [Group Q] where
  project : G →* Q
  representative : Q → G
  project_representative : ∀ q, project (representative q) = q
  mem_iff_project_eq_one : ∀ g : G, g ∈ E ↔ project g = 1

namespace CosetSection

open scoped Matrix

variable {G Q : Type*} [Group G] [Group Q] {E : Subgroup G} (C : CosetSection E Q)

/-- A group element is determined by its coset and its subgroup offset. -/
def addressEquiv : Q × E ≃ G where
  toFun p := C.representative p.1 * p.2.val
  invFun g := (C.project g, ⟨(C.representative (C.project g))⁻¹ * g, by
    apply (C.mem_iff_project_eq_one _).mpr
    rw [map_mul, map_inv, C.project_representative, inv_mul_cancel]⟩)
  left_inv := by
    rintro ⟨q, u⟩
    have h : C.project (C.representative q * u.val) = q := by
      rw [map_mul, C.project_representative, (C.mem_iff_project_eq_one _).mp u.property, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (C.representative (C.project (C.representative q * u.val)))⁻¹ *
      (C.representative q * u.val) = u.val
    rw [h, inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left _ _

@[simp] theorem addressEquiv_apply (q : Q) (u : E) :
    C.addressEquiv (q, u) = C.representative q * u.val := rfl

private def offset (g : G) (i j : Q) (h : C.project g * j = i) : E :=
  ⟨(C.representative i)⁻¹ * g * C.representative j, by
    apply (C.mem_iff_project_eq_one _).mpr
    rw [map_mul, map_mul, map_inv, C.project_representative, C.project_representative,
      mul_assoc, h, inv_mul_cancel]⟩

variable [DecidableEq Q]

private def entry (g : G) (i j : Q) : MonoidAlgebra Bit E :=
  if h : C.project g * j = i then MonoidAlgebra.of Bit E (C.offset g i j h) else 0

variable [Fintype Q]

private def action : G →* Matrix Q Q (MonoidAlgebra Bit E) where
  toFun g := Matrix.of (C.entry g)
  map_one' := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      have h : C.project 1 * i = i := by rw [map_one, one_mul]
      have hz : C.offset 1 i i h = 1 := by
        apply Subtype.ext
        change (C.representative i)⁻¹ * 1 * C.representative i = 1
        rw [mul_one, inv_mul_cancel]
      change C.entry 1 i i = _
      rw [entry, dif_pos h, hz, map_one, Matrix.one_apply, if_pos rfl]
    · have h : C.project 1 * j ≠ i := by simpa only [map_one, one_mul] using Ne.symm hij
      change C.entry 1 i j = _
      rw [entry, dif_neg h, Matrix.one_apply, if_neg hij]
  map_mul' a b := by
    apply Matrix.ext
    intro i j
    let k := C.project b * j
    have hb : C.project b * j = k := rfl
    change C.entry (a * b) i j = (Matrix.of (C.entry a) * Matrix.of (C.entry b)) i j
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases ha : C.project a * k = i
      · have hab : C.project (a * b) * j = i := by rw [map_mul, mul_assoc, hb, ha]
        simp only [Matrix.of_apply, entry, dif_pos ha, dif_pos hb, dif_pos hab]
        rw [← map_mul]
        apply congrArg (MonoidAlgebra.of Bit E)
        apply Subtype.ext
        change (C.representative i)⁻¹ * (a * b) * C.representative j =
          ((C.representative i)⁻¹ * a * C.representative k) *
            ((C.representative k)⁻¹ * b * C.representative j)
        group
      · have hab : C.project (a * b) * j ≠ i := by rwa [map_mul, mul_assoc, hb]
        simp only [Matrix.of_apply, entry, dif_neg ha, dif_neg hab, zero_mul]
    · intro l _ hl
      have hl' : C.project b * j ≠ l := fun h => hl (h.symm.trans hb)
      change C.entry a i l * C.entry b l j = 0
      simp only [entry, dif_neg hl', mul_zero]
    · simp

/-- The regular representation over the subgroup algebra in the chosen coordinates. -/
def regular : MonoidAlgebra Bit G →ₐ[Bit] Matrix Q Q (MonoidAlgebra Bit E) :=
  MonoidAlgebra.lift Bit _ G C.action

section Naturality

variable {G' : Type*} [Group G'] {E' : Subgroup G'} (D : CosetSection E' Q)

theorem regular_natural (f : G →* G') (fE : E →* E')
    (hproject : ∀ g, D.project (f g) = C.project g)
    (hrep : ∀ q, f (C.representative q) = D.representative q)
    (hsub : ∀ e : E, (fE e).val = f e.val) (x : MonoidAlgebra Bit G) :
    (C.regular x).map (MonoidAlgebra.mapDomainAlgHom Bit Bit fE) =
      D.regular (MonoidAlgebra.mapDomainAlgHom Bit Bit f x) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have hoff : (MonoidAlgebra.mapDomainAlgHom Bit Bit f) (MonoidAlgebra.of Bit G g) =
        MonoidAlgebra.of Bit G' (f g) := MonoidAlgebra.mapDomain_single
    rw [hoff, regular, regular, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    apply Matrix.ext
    intro i j
    change (MonoidAlgebra.mapDomainAlgHom Bit Bit fE) (C.entry g i j) = D.entry (f g) i j
    by_cases h : C.project g * j = i
    · have h' : D.project (f g) * j = i := by rw [hproject, h]
      rw [entry, entry, dif_pos h, dif_pos h']
      refine MonoidAlgebra.mapDomain_single.trans (congrArg (MonoidAlgebra.of Bit E') ?_)
      apply Subtype.ext
      rw [hsub]
      change f ((C.representative i)⁻¹ * g * C.representative j) =
        (D.representative i)⁻¹ * f g * D.representative j
      simp only [map_mul, map_inv, hrep]
    · have h' : D.project (f g) * j ≠ i := by rwa [hproject]
      rw [entry, entry, dif_neg h, dif_neg h', map_zero]
  | add x y hx hy =>
    apply Matrix.ext
    intro i j
    simp only [map_add, Matrix.map_apply, Matrix.add_apply]
    exact congrArg₂ (· + ·) (congrFun (congrFun hx i) j) (congrFun (congrFun hy i) j)
  | smul a x hx =>
    apply Matrix.ext
    intro i j
    simp only [map_smul, Matrix.map_apply, Matrix.smul_apply]
    exact congrArg (a • ·) (congrFun (congrFun hx i) j)

end Naturality

variable [Finite G]

/-- Collect the group coefficients at the chosen addresses. -/
def coefficients : MonoidAlgebra Bit G →ₗ[Bit] (Q → MonoidAlgebra Bit E) where
  toFun x q := MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm (fun u => x.coeff (C.addressEquiv (q, u))))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

omit [DecidableEq Q] [Fintype Q] in
@[simp] theorem coefficients_coeff (x : MonoidAlgebra Bit G) (q : Q) (u : E) :
    (C.coefficients x q).coeff u = x.coeff (C.representative q * u.val) := rfl

theorem coefficients_mul (x y : MonoidAlgebra Bit G) :
    C.coefficients (x * y) = (C.regular x).mulVec (C.coefficients y) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    funext q
    let r := (C.project a)⁻¹ * q
    have hr : C.project a * r = q := mul_inv_cancel_left _ _
    rw [regular, MonoidAlgebra.lift_of, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
    · apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro u
      change ((MonoidAlgebra.single a 1) * y).coeff (C.representative q * u.val) =
        (C.entry a q r * C.coefficients y r).coeff u
      rw [entry, dif_pos hr]
      change ((MonoidAlgebra.single a 1) * y).coeff (C.representative q * u.val) =
        ((MonoidAlgebra.single (C.offset a q r hr) 1) * C.coefficients y r).coeff u
      simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, coefficients_coeff]
      congr 1
      change a⁻¹ * (C.representative q * u.val) =
        C.representative r * (((C.representative q)⁻¹ * a * C.representative r)⁻¹ * u.val)
      group
    · intro s _ hsr
      have hs : C.project a * s ≠ q := fun he => hsr (mul_left_cancel (he.trans hr.symm))
      change C.entry a q s * C.coefficients y s = 0
      rw [entry, dif_neg hs, zero_mul]
    · simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, Matrix.add_mulVec]
  | smul k a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, Matrix.smul_mulVec]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Expand each entry of a matrix over the subgroup algebra. -/
def expand :
    Matrix J J (MonoidAlgebra Bit G) →+* Matrix (J × Q) (J × Q) (MonoidAlgebra Bit E) :=
  (Matrix.compRingEquiv J Q (MonoidAlgebra Bit E)).toRingHom.comp C.regular.toRingHom.mapMatrix

private def coordinateEquiv : Line J G ≃ₗ[Bit] Line (J × Q) E :=
  LinearEquiv.funCongrLeft Bit Bit
    ((Equiv.prodAssoc J Q E).trans ((Equiv.refl J).prodCongr C.addressEquiv))

private theorem coordinateEquiv_regular (K : Matrix J J (MonoidAlgebra Bit G)) (x : Line J G) :
    C.coordinateEquiv (regularLine K x) = regularLine (C.expand K) (C.coordinateEquiv x) := by
  funext ⟨⟨i, q⟩, u⟩
  change (C.coefficients (∑ j, K i j * lineOfCoefficients.symm x j) q).coeff u =
    (∑ p : J × Q, C.regular (K i p.1) q p.2 *
      lineOfCoefficients.symm (C.coordinateEquiv x) p).coeff u
  have he (j : J) (r : Q) : lineOfCoefficients.symm (C.coordinateEquiv x) (j, r) =
      C.coefficients (lineOfCoefficients.symm x j) r := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    rfl
  simp only [map_sum, Finset.sum_apply, Fintype.sum_prod_type, he, coefficients_mul, Matrix.mulVec, dotProduct]

theorem expand_rank (K : Matrix J J (MonoidAlgebra Bit G)) :
    Module.finrank Bit (regularLine (C.expand K)).range = Module.finrank Bit (regularLine K).range := by
  let e := C.coordinateEquiv (J := J)
  have h : (regularLine (C.expand K)).comp e.toLinearMap = e.toLinearMap.comp (regularLine K) :=
    LinearMap.ext fun x => (C.coordinateEquiv_regular K x).symm
  rw [← LinearMap.range_comp_of_range_eq_top (regularLine (C.expand K)) e.range, h, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm

theorem expand_injective : Function.Injective (C.expand (J := J)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  intro K L h
  apply regularLine_injective
  apply LinearMap.ext
  intro x
  apply C.coordinateEquiv.injective
  rw [C.coordinateEquiv_regular, C.coordinateEquiv_regular, h]

omit [Finite G] in
theorem expand_natural {G' : Type*} [Group G'] {E' : Subgroup G'}
    (D : CosetSection E' Q) (f : G →* G') (fE : E →* E')
    (hproject : ∀ g, D.project (f g) = C.project g)
    (hrep : ∀ q, f (C.representative q) = D.representative q)
    (hsub : ∀ e : E, (fE e).val = f e.val) (K : Matrix J J (MonoidAlgebra Bit G)) :
    (C.expand K).map (MonoidAlgebra.mapDomainAlgHom Bit Bit fE) =
      D.expand (K.map (MonoidAlgebra.mapDomainAlgHom Bit Bit f)) := by
  apply Matrix.ext
  rintro ⟨i, q⟩ ⟨j, r⟩
  exact congrFun (congrFun (C.regular_natural D f fE hproject hrep hsub (K i j)) q) r

end CosetSection

end

end QLDPCEncoding
