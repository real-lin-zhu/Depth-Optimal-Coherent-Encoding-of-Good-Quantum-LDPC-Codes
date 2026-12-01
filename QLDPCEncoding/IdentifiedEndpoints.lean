import QLDPCEncoding.Encoder
import QLDPCEncoding.LabelledLine

/-!
# Identifying the labelled endpoints with their pivot coordinates

An endpoint identification records the original check labels and keeps
free coordinates fixed. Restricting to the pivot labels amounts to
reindexing the outputs of the original endpoint maps.
-/

namespace QLDPCEncoding

noncomputable section

variable {A B C D G : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]

/-- Reindex the label of a line and preserve its address. -/
def relabelLine (e : A ≃ C) : Line A G ≃ₗ[Bit] Line C G :=
  LinearEquiv.funCongrLeft Bit Bit (e.symm.prodCongr (Equiv.refl G))

@[simp] theorem relabelLine_apply (e : A ≃ C) (x : Line A G) (c : C) (g : G) :
    relabelLine e x (c, g) = x (e.symm c, g) := rfl

theorem transpose_relabelLine (e : A ≃ C) :
    transpose (relabelLine (G := G) e).toLinearMap =
      (relabelLine e.symm).toLinearMap := by
  rw [relabelLine, transpose_funCongrLeft]
  rfl

/-- Relabelling both endpoint outputs keeps the matched X summand unchanged. -/
theorem xTerm_relabel {C' D' : Type} [Fintype C'] [Fintype D']
    (T : Line A G →ₗ[Bit] Line C G) (S : Line B G →ₗ[Bit] Line D G)
    (e : C ≃ C') (f : D ≃ D') :
    xTerm ((relabelLine e).toLinearMap.comp T) ((relabelLine f).toLinearMap.comp S) =
      xTerm T S := by
  unfold xTerm
  rw [transpose_comp, transpose_relabelLine]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun p => y (e p.1, p.2), ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext ⟨c, d, g⟩
      have he := congrFun (LinearMap.mem_ker.mp hy) (e c, f d, g)
      change S (fun p => y (e c, p.1, p.2)) (f.symm (f d), g) = 0 at he
      rw [Equiv.symm_apply_apply] at he
      exact he
    · rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun p => y (e.symm p.1, p.2), ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext ⟨c, d, g⟩
      exact congrFun (LinearMap.mem_ker.mp hy) (e.symm c, f.symm d, g)
    · funext ⟨a, b, g⟩
      change (transpose T) (fun p => y (e.symm (e p.1), b, p.2)) (a, g) =
        (transpose T) (fun p => y (p.1, b, p.2)) (a, g)
      simp only [Equiv.symm_apply_apply]

/-- Relabelling both endpoint outputs keeps the unmatched Z summand unchanged. -/
theorem zTerm_relabel {C' D' : Type} [Fintype C'] [Fintype D']
    (T : Line A G →ₗ[Bit] Line C G) (S : Line B G →ₗ[Bit] Line D G)
    (e : C ≃ C') (f : D ≃ D') :
    zTerm ((relabelLine e).toLinearMap.comp T) ((relabelLine f).toLinearMap.comp S) =
      zTerm T S := by
  unfold zTerm
  rw [transpose_comp, transpose_relabelLine]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun p => y (p.1, f p.2.1, p.2.2), ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext ⟨c, d, g⟩
      have he := congrFun (LinearMap.mem_ker.mp hy) (e c, f d, g)
      change T (fun p => y (p.1, f d, p.2)) (e.symm (e c), g) = 0 at he
      rw [Equiv.symm_apply_apply] at he
      exact he
    · rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun p => y (p.1, f.symm p.2.1, p.2.2), ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext ⟨c, d, g⟩
      exact congrFun (LinearMap.mem_ker.mp hy) (e.symm c, f.symm d, g)
    · funext ⟨a, b, g⟩
      change (transpose S) (fun p => y (a, f.symm (f p.1), p.2)) (b, g) =
        (transpose S) (fun p => y (a, p.1, p.2)) (b, g)
      simp only [Equiv.symm_apply_apply]

variable [DecidableEq A]

/-- Separation of the physical endpoints, with their syndrome labels. -/
structure IdentifiedEndpoints (T : Bool → Line A G →ₗ[Bit] Line C G) where
  separated : SeparatedEndpoints A G
  labels : (i : Bool) → C ≃ separated.pivot i
  endpoint_eq : ∀ i, separated.endpoint i = (relabelLine (labels i)).toLinearMap.comp (T i)
  fixes_free : ∀ a ∉ separated.pivot false ∪ separated.pivot true,
    ∀ (x : Line A G) (g : G), separated.changeOfBasis x (a, g) = x (a, g)

namespace IdentifiedEndpoints

variable {T : Bool → Line A G →ₗ[Bit] Line C G} (S : IdentifiedEndpoints T)

theorem card_pivot (i : Bool) : (S.separated.pivot i).card = Fintype.card C := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (S.labels i)).symm

include S in
theorem endpoint_surjective (i : Bool) : Function.Surjective (T i) := by
  intro y
  let z := relabelLine (S.labels i) y
  refine ⟨S.separated.changeOfBasis (padLine (S.separated.pivot i) z), ?_⟩
  apply (relabelLine (S.labels i)).injective
  have h := DFunLike.congr_fun (S.separated.separates i) (padLine (S.separated.pivot i) z)
  rw [S.endpoint_eq i] at h
  change relabelLine (S.labels i) (T i (S.separated.changeOfBasis
    (padLine (S.separated.pivot i) z))) = selectLine (S.separated.pivot i)
      (padLine (S.separated.pivot i) z) at h
  rw [selectLine_padLine] at h
  exact h

end IdentifiedEndpoints

private def pivotSideEmbedding (columns : Bool × C ↪ A) (i : Bool) : C ↪ A :=
  ⟨fun c => columns (i, c), fun _ _ h => congrArg Prod.snd (columns.injective h)⟩

/-- Labels selected for one endpoint of a full-rank stack. -/
def pivotSide (columns : Bool × C ↪ A) (i : Bool) : Finset A :=
  Finset.univ.map (pivotSideEmbedding columns i)

private def pivotSideEquiv (columns : Bool × C ↪ A) (i : Bool) : C ≃ pivotSide columns i :=
  Equiv.ofBijective (fun c => ⟨columns (i, c), Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => congrArg Prod.snd (columns.injective (congrArg Subtype.val h)),
      fun p => by
        obtain ⟨c, _, hc⟩ := Finset.mem_map.mp p.property
        exact ⟨c, Subtype.ext hc⟩⟩

private theorem pivotSides_disjoint (columns : Bool × C ↪ A) :
    Disjoint (pivotSide columns false) (pivotSide columns true) := by
  apply Finset.disjoint_left.mpr
  intro a h₀ h₁
  obtain ⟨c, _, hc⟩ := Finset.mem_map.mp h₀
  obtain ⟨d, _, hd⟩ := Finset.mem_map.mp h₁
  have h : (false, c) = (true, d) := columns.injective (hc.trans hd.symm)
  exact Bool.noConfusion (congrArg Prod.fst h)

/-- Use a pivot projection and a complement-fixing change to identify
the two separated endpoints. -/
def identifyEndpoints (T : Bool → Line A G →ₗ[Bit] Line C G)
    (columns : Bool × C ↪ A) (Q : Line A G ≃ₗ[Bit] Line A G)
    (hQ : ∀ i x c g, T i (Q x) (c, g) = x (columns (i, c), g))
    (hfree : ∀ a ∉ Set.range columns, ∀ (x : Line A G) (g : G), Q x (a, g) = x (a, g)) :
    IdentifiedEndpoints T where
  separated :=
    { pivot := pivotSide columns
      disjoint := pivotSides_disjoint columns
      endpoint := fun i => (relabelLine (pivotSideEquiv columns i)).toLinearMap.comp (T i)
      changeOfBasis := Q
      separates := fun i => by
        apply LinearMap.ext
        intro x
        funext ⟨p, g⟩
        change T i (Q x) ((pivotSideEquiv columns i).symm p, g) = x (p.val, g)
        rw [hQ]
        exact congrArg (fun a => x (a, g))
          (congrArg Subtype.val ((pivotSideEquiv columns i).apply_symm_apply p)) }
  labels := pivotSideEquiv columns
  endpoint_eq := fun _ => rfl
  fixes_free := fun a ha x g => hfree a (by
    rintro ⟨⟨i, c⟩, rfl⟩
    apply ha
    have hm : columns (i, c) ∈ pivotSide columns i :=
      Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩
    cases i
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ hm) x g

end

end QLDPCEncoding
