import QLDPCEncoding.LabelledLine
import QLDPCEncoding.NativeChecks
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Literal parity-check matrices and their row spaces

The kernel bases are lifted one address at a time and pulled back from
the corresponding local views. The transpose of each synthesis map
then reads the original tensor-basis check at its physical corner.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

section Kernels

variable {A B C D G : Type}

private theorem range_leftLine_eq_ker
    (U : Line C G →ₗ[Bit] Line A G) (T : Line A G →ₗ[Bit] Line D G)
    (h : LinearMap.range U = LinearMap.ker T) :
    LinearMap.range (leftLine (B := B) U) = LinearMap.ker (leftLine (B := B) T) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext ⟨d, b, g⟩
    have hm : U (fun p => y (p.1, b, p.2)) ∈ LinearMap.ker T :=
      h ▸ LinearMap.mem_range_self U _
    exact congrFun (LinearMap.mem_ker.mp hm) (d, g)
  · intro hx
    have hr (b : B) : (fun p => x (p.1, b, p.2)) ∈ LinearMap.range U := by
      rw [h, LinearMap.mem_ker]
      funext ⟨d, g⟩
      exact congrFun (LinearMap.mem_ker.mp hx) (d, b, g)
    choose pre hpre using hr
    refine ⟨fun p => pre p.2.1 (p.1, p.2.2), ?_⟩
    funext ⟨a, b, g⟩
    exact congrFun (hpre b) (a, g)

private theorem range_rightLine_eq_ker
    (U : Line C G →ₗ[Bit] Line B G) (T : Line B G →ₗ[Bit] Line D G)
    (h : LinearMap.range U = LinearMap.ker T) :
    LinearMap.range (rightLine (A := A) U) = LinearMap.ker (rightLine (A := A) T) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext ⟨a, d, g⟩
    have hm : U (fun p => y (a, p.1, p.2)) ∈ LinearMap.ker T :=
      h ▸ LinearMap.mem_range_self U _
    exact congrFun (LinearMap.mem_ker.mp hm) (d, g)
  · intro hx
    have hr (a : A) : (fun p => x (a, p.1, p.2)) ∈ LinearMap.range U := by
      rw [h, LinearMap.mem_ker]
      funext ⟨d, g⟩
      exact congrFun (LinearMap.mem_ker.mp hx) (a, d, g)
    choose pre hpre using hr
    refine ⟨fun p => pre p.1 p.2, ?_⟩
    funext ⟨a, b, g⟩
    exact congrFun (hpre a) (b, g)

variable [Fintype C]

/-- Synthesis by the chosen local basis of one check kernel. -/
def kernelBasisMap (T : Bits A →ₗ[Bit] Bits B) (b : Module.Basis C Bit (LinearMap.ker T)) :
    Bits C →ₗ[Bit] Bits A :=
  (LinearMap.ker T).subtype.comp b.equivFun.symm.toLinearMap

theorem kernelBasisMap_injective (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) : Function.Injective (kernelBasisMap T b) :=
  Subtype.val_injective.comp b.equivFun.symm.injective

theorem range_kernelBasisMap (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) :
    LinearMap.range (kernelBasisMap T b) = LinearMap.ker T := by
  rw [kernelBasisMap, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective), Submodule.range_subtype]

private theorem kernelBasisMap_single (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) (i : C) :
    kernelBasisMap T b (by classical exact Pi.single i 1) = (b i).val := by
  classical
  simp [kernelBasisMap, Module.Basis.equivFun_symm_apply, Pi.single_apply]

/-- Lift a local kernel basis independently at every address, then return
to the physical labelled line. -/
def kernelLineLift (T : Bits A →ₗ[Bit] Bits B) (b : Module.Basis C Bit (LinearMap.ker T))
    (view : Equiv.Perm (A × G)) : Line C G →ₗ[Bit] Line A G :=
  (LinearEquiv.funCongrLeft Bit Bit view).symm.toLinearMap.comp (atAddresses (kernelBasisMap T b))

theorem kernelLineLift_injective (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) (view : Equiv.Perm (A × G)) :
    Function.Injective (kernelLineLift T b view) :=
  (LinearEquiv.funCongrLeft Bit Bit view).symm.injective.comp
    (atAddresses_injective _ (kernelBasisMap_injective T b))

theorem range_kernelLineLift [Fintype A] [Fintype B] [Fintype G]
    (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) (view : Equiv.Perm (A × G)) :
    LinearMap.range (kernelLineLift T b view) =
      LinearMap.ker ((atAddresses T).comp (LinearEquiv.funCongrLeft Bit Bit view).toLinearMap) := by
  rw [kernelLineLift, LinearMap.range_comp, range_atAddresses_eq_ker _ _ (range_kernelBasisMap T b),
    map_ker_symm]

variable [Fintype A] [Fintype G]

private theorem transpose_kernelBasisMap_apply (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) (x : Bits A) (i : C) :
    transpose (kernelBasisMap T b) x i = ∑ a, (b i).val a * x a := by
  classical
  have h := wordPairing_wordLinearMapTranspose (transpose (kernelBasisMap T b))
    (Pi.single i 1) x
  change wordPairing (transpose (transpose (kernelBasisMap T b)) (Pi.single i 1)) x =
    wordPairing (Pi.single i 1) (transpose (kernelBasisMap T b) x) at h
  rw [transpose_transpose, kernelBasisMap_single] at h
  simpa [wordPairing_apply, dotProduct, Pi.single_apply] using h.symm

theorem transpose_kernelLineLift_apply (T : Bits A →ₗ[Bit] Bits B)
    (b : Module.Basis C Bit (LinearMap.ker T)) (view : Equiv.Perm (A × G))
    (x : Line A G) (i : C) (g : G) :
    transpose (kernelLineLift T b view) x (i, g) = ∑ a, (b i).val a * x (view (a, g)) := by
  rw [kernelLineLift, transpose_comp, transpose_atAddresses, LinearEquiv.funCongrLeft_symm,
    transpose_funCongrLeft, Equiv.symm_symm, LinearMap.comp_apply, atAddresses_apply,
    transpose_kernelBasisMap_apply]
  rfl

end Kernels

section Checks

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq G]

variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)

/-- Check synthesis for the X tensor at one orientation. -/
def xCornerSynthesis (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (l r : Bool) :
    Bits (Face C F G) →ₗ[Bit] Bits (Face A B G) :=
  (leftLine (transpose (L.leftEndpoint H l))).comp
    (rightLine (kernelLineLift J.mulVecLin K (R.rightOrientation r)))

/-- Check synthesis for the Z tensor at one orientation. -/
def zCornerSynthesis (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (l r : Bool) :
    Bits (Face E D G) →ₗ[Bit] Bits (Face A B G) :=
  (rightLine (transpose (R.rightEndpoint J r))).comp
    (leftLine (kernelLineLift H.mulVecLin K (L.leftOrientation l)))

theorem range_xCornerSynthesis (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (l r : Bool) :
    LinearMap.range (xCornerSynthesis L R H J K l r) =
      xTerm (L.leftEndpoint H l) (R.rightEndpoint J r) := by
  rw [xCornerSynthesis, LinearMap.range_comp, xTerm,
    range_rightLine_eq_ker _ (R.rightEndpoint J r)]
  rw [R.rightEndpoint_view, range_kernelLineLift]

theorem range_zCornerSynthesis (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (l r : Bool) :
    LinearMap.range (zCornerSynthesis L R H J K l r) =
      zTerm (L.leftEndpoint H l) (R.rightEndpoint J r) := by
  rw [zCornerSynthesis, LinearMap.range_comp, zTerm,
    range_leftLine_eq_ker _ (L.leftEndpoint H l)]
  rw [L.leftEndpoint_view, range_kernelLineLift]

private theorem wordPairing_cornerCheck
    (l r : Bool) (g : G) (u : Bits A) (v : Bits B) (x : Bits (Face A B G)) :
    wordPairing (cornerCheck L R l r g u v) x =
      ∑ a, ∑ b, u a * v b * x (L.corner R l r (a, b, g)) := by
  let e : Equiv.Perm (Face A B G) :=
    ⟨L.corner R l r, L.corner R l r, L.corner_involutive R l r, L.corner_involutive R l r⟩
  have h : wordPairing (cornerCheck L R l r g u v) x =
      ∑ p : Face A B G, (if p.2.2 = g then u p.1 * v p.2.1 else 0) * x (L.corner R l r p) := by
    simp only [wordPairing_apply, dotProduct]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro p _
    change (if (L.corner R l r (L.corner R l r p)).2.2 = g then
      u (L.corner R l r (L.corner R l r p)).1 * v (L.corner R l r (L.corner R l r p)).2.1
      else 0) * x (L.corner R l r p) = _
    rw [L.corner_involutive R l r p]
  rw [h]
  simp_rw [Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem leftEndpoint_local_apply (l : Bool) (x : Line A G) (c : C) (g : G) :
    L.leftEndpoint H l x (c, g) = ∑ a, H c a * x (L.leftOrientation l (a, g)) := by
  rw [L.leftEndpoint_view]
  rfl

private theorem rightEndpoint_local_apply (r : Bool) (x : Line B G) (d : D) (g : G) :
    R.rightEndpoint J r x (d, g) = ∑ b, J d b * x (R.rightOrientation r (b, g)) := by
  rw [R.rightEndpoint_view]
  rfl

theorem transpose_xCornerSynthesis_apply (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (l r : Bool) (x : Bits (Face A B G)) (c : C) (f : F) (g : G) :
    transpose (xCornerSynthesis L R H J K l r) x (c, f, g) =
      wordPairing (cornerCheck L R l r g (H c) (K f).val) x := by
  rw [xCornerSynthesis, transpose_comp, transpose_rightLine, transpose_leftLine,
    transpose_transpose, wordPairing_cornerCheck]
  simp only [LinearMap.comp_apply, rightLine_apply, transpose_kernelLineLift_apply,
    PairedLabels.rightOrientation_apply, leftLine_apply, leftEndpoint_local_apply,
    PairedLabels.leftOrientation_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [PairedLabels.corner, mul_assoc]
  ring

theorem transpose_zCornerSynthesis_apply (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (l r : Bool) (x : Bits (Face A B G)) (e : E) (d : D) (g : G) :
    transpose (zCornerSynthesis L R H J K l r) x (e, d, g) =
      wordPairing (cornerCheck L R l r g (K e).val (J d)) x := by
  rw [zCornerSynthesis, transpose_comp, transpose_leftLine, transpose_rightLine,
    transpose_transpose, wordPairing_cornerCheck]
  simp only [LinearMap.comp_apply, leftLine_apply, transpose_kernelLineLift_apply,
    PairedLabels.leftOrientation_apply, rightLine_apply, rightEndpoint_local_apply,
    PairedLabels.rightOrientation_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [PairedLabels.corner, mul_assoc]

end Checks

section Stacks

variable {ι κ : Type}

private def joinCorners (S : Bool → Bits κ →ₗ[Bit] Bits ι) :
    Bits (Bool × κ) →ₗ[Bit] Bits ι :=
  (S false).comp (LinearMap.funLeft Bit Bit (Prod.mk false)) +
    (S true).comp (LinearMap.funLeft Bit Bit (Prod.mk true))

private theorem joinCorners_apply (S : Bool → Bits κ →ₗ[Bit] Bits ι) (y : Bits (Bool × κ)) :
    joinCorners S y = S false (fun j => y (false, j)) + S true (fun j => y (true, j)) := rfl

private theorem range_joinCorners (S : Bool → Bits κ →ₗ[Bit] Bits ι) :
    LinearMap.range (joinCorners S) = LinearMap.range (S false) ⊔ LinearMap.range (S true) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, LinearMap.mem_range_self _ _, _,
      LinearMap.mem_range_self _ _, rfl⟩
  · intro hx
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨fun p => if p.1 then v p.2 else u p.2, ?_⟩
    simp [joinCorners_apply]

private theorem joinCorners_single (S : Bool → Bits κ →ₗ[Bit] Bits ι) (i : Bool) (j : κ) :
    joinCorners S (@Pi.single (Bool × κ) (fun _ => Bit) _ (Classical.decEq _) (i, j) 1) =
      S i (by classical exact Pi.single j 1) := by
  classical
  have hs (b : Bool) :
      (fun k => @Pi.single (Bool × κ) (fun _ => Bit) _ (Classical.decEq _) (i, j) 1 (b, k)) =
      if b = i then Pi.single j 1 else 0 := by
    funext k
    by_cases h : b = i
    · subst b
      simp [Pi.single_apply, Prod.mk.injEq]
    · simp [Pi.single_apply, Prod.mk.injEq, h, Ne.symm h]
  rw [joinCorners_apply, hs, hs]
  cases i <;> simp

variable [Fintype ι] [Fintype κ]

theorem pairing_parityCheckRow (T : Bits ι →ₗ[Bit] Bits κ) (j : κ) (x : Bits ι) :
    wordPairing (parityCheckRow T j) x = T x j := by
  classical
  rw [parityCheckRow, wordPairing_wordLinearMapTranspose]
  simp [wordPairing_apply, dotProduct, Pi.single_apply]

private theorem parityCheckRow_transpose_joinCorners_pairing
    (S : Bool → Bits κ →ₗ[Bit] Bits ι) (i : Bool) (j : κ) (x : Bits ι) :
    wordPairing (parityCheckRow (transpose (joinCorners S)) (i, j)) x =
      transpose (S i) x j := by
  classical
  have hh := pairing_parityCheckRow (transpose (S i)) j x
  rw [parityCheckRow] at hh ⊢
  change wordPairing (transpose (transpose (S i)) (Pi.single j 1)) x =
    transpose (S i) x j at hh
  change wordPairing (transpose (transpose (joinCorners S))
    (@Pi.single (Bool × κ) (fun _ => Bit) _ (Classical.decEq _) (i, j) 1)) x = _
  rw [transpose_transpose, joinCorners_single]
  rwa [transpose_transpose] at hh

private theorem eq_of_pairings {u v : Bits ι} (h : ∀ x, wordPairing u x = wordPairing v x) :
    u = v := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro x
  rw [sub_dotProduct]
  exact sub_eq_zero.mpr (h x)

end Stacks

section LiteralChecks

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq G]

variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)

/-- The original X checks, indexed by corner class, two basis labels and address. -/
def nativeXChecks (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    Bits (Face A B G) →ₗ[Bit] Bits (Bool × Face C F G) :=
  transpose (joinCorners fun h => xCornerSynthesis L R H J K h h)

/-- The original Z checks on the two unmatched corner classes. -/
def nativeZChecks (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    Bits (Face A B G) →ₗ[Bit] Bits (Bool × Face E D G) :=
  transpose (joinCorners fun h => zCornerSynthesis L R H J K (!h) h)

theorem nativeXChecks_row (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (h : Bool) (c : C) (f : F) (g : G) :
    parityCheckRow (nativeXChecks L R H J K) (h, c, f, g) =
      cornerCheck L R h h g (H c) (K f).val := by
  apply eq_of_pairings
  intro x
  rw [nativeXChecks, parityCheckRow_transpose_joinCorners_pairing]
  exact transpose_xCornerSynthesis_apply L R H J K h h x c f g

theorem nativeZChecks_row (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (h : Bool) (e : E) (d : D) (g : G) :
    parityCheckRow (nativeZChecks L R H J K) (h, e, d, g) =
      cornerCheck L R (!h) h g (K e).val (J d) := by
  apply eq_of_pairings
  intro x
  rw [nativeZChecks, parityCheckRow_transpose_joinCorners_pairing]
  exact transpose_zCornerSynthesis_apply L R H J K (!h) h x e d g

/-- The matched summands of the X row space in equation `eq:spaces`. -/
theorem nativeXChecks_rowSpace (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) :
    (parityCheckRowCode (nativeXChecks L R H J K)).carrier =
      xTerm (L.leftEndpoint H false) (R.rightEndpoint J false) ⊔
        xTerm (L.leftEndpoint H true) (R.rightEndpoint J true) := by
  change LinearMap.range (transpose (nativeXChecks L R H J K)) = _
  rw [nativeXChecks, transpose_transpose, range_joinCorners, range_xCornerSynthesis,
    range_xCornerSynthesis]

/-- The unmatched summands of the Z row space in equation `eq:spaces`. -/
theorem nativeZChecks_rowSpace (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) :
    (parityCheckRowCode (nativeZChecks L R H J K)).carrier =
      zTerm (L.leftEndpoint H true) (R.rightEndpoint J false) ⊔
        zTerm (L.leftEndpoint H false) (R.rightEndpoint J true) := by
  change LinearMap.range (transpose (nativeZChecks L R H J K)) = _
  rw [nativeZChecks, transpose_transpose, range_joinCorners, range_zCornerSynthesis,
    range_zCornerSynthesis]
  rfl

/-- The literal native rows form a commuting binary CSS check family. -/
theorem nativeChecks_orthogonal
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (p : Bool × Face E D G) (q : Bool × Face C F G) :
    wordPairing (parityCheckRow (nativeZChecks L R H J KA) p)
      (parityCheckRow (nativeXChecks L R H J KB) q) = 0 := by
  rcases p with ⟨j, e, d, x⟩
  rcases q with ⟨i, c, f, y⟩
  rw [nativeZChecks_row, nativeXChecks_row]
  have ha : wordPairing (H c) (KA e).val = 0 :=
    congrFun (LinearMap.mem_ker.mp (KA e).property) c
  have hb : wordPairing (KB f).val (J d) = 0 := by
    change dotProduct (KB f).val (J d) = 0
    rw [dotProduct_comm]
    exact congrFun (LinearMap.mem_ker.mp (KB f).property) d
  rw [wordPairing_apply, dotProduct_comm, ← wordPairing_apply]
  exact cornerCheck_orthogonal L R i j y x _ _ _ _ ha hb

end LiteralChecks

section Independence

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem transpose_injective_of_surjective (T : Bits ι →ₗ[Bit] Bits κ)
    (hT : Function.Surjective T) : Function.Injective (transpose T) := by
  obtain ⟨S, hS⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  have h : (transpose S).comp (transpose T) = LinearMap.id := by
    rw [← transpose_comp, hS, transpose_id]
  have he : Function.LeftInverse (transpose S) (transpose T) := fun x => DFunLike.congr_fun h x
  exact he.injective

private theorem transpose_surjective_of_injective (T : Bits ι →ₗ[Bit] Bits κ)
    (hT : Function.Injective T) : Function.Surjective (transpose T) := by
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  have h : (transpose T).comp (transpose S) = LinearMap.id := by
    rw [← transpose_comp, hS, transpose_id]
  have he : Function.RightInverse (transpose S) (transpose T) := fun x => DFunLike.congr_fun h x
  exact he.surjective

private theorem joinCorners_injective (S : Bool → Bits κ →ₗ[Bit] Bits ι)
    (hS : ∀ i, Function.Injective (S i))
    (hd : Disjoint (LinearMap.range (S false)) (LinearMap.range (S true))) :
    Function.Injective (joinCorners S) := by
  apply LinearMap.ker_eq_bot.mp
  ext x
  constructor
  · intro hx
    have hs := LinearMap.mem_ker.mp hx
    rw [joinCorners_apply] at hs
    let u := fun j => x (false, j)
    let v := fun j => x (true, j)
    have he : S false u = S true v := by
      change S false u + S true v = 0 at hs
      calc
        _ = (S false u + S true v) + S true v := by
          rw [add_assoc, binary_add_self, add_zero]
        _ = _ := by rw [hs, zero_add]
    have h0 : S false u = 0 := Submodule.disjoint_def.mp hd _
      (LinearMap.mem_range_self _ _) (he.symm ▸ LinearMap.mem_range_self (S true) v)
    have hu : u = 0 := (hS false) (by simpa only [map_zero] using h0)
    have hv : v = 0 := (hS true) (by simpa only [map_zero] using he.symm.trans h0)
    rw [Submodule.mem_bot]
    funext ⟨i, j⟩
    cases i
    · exact congrFun hu j
    · exact congrFun hv j
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _

end Independence

section LiteralIndependence

variable {A B C D E F G : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]

private theorem injective_leftLine {U V T : Type} (S : Line U G →ₗ[Bit] Line V G)
    (hS : Function.Injective S) : Function.Injective (leftLine (B := T) S) := by
  intro x y h
  funext ⟨u, t, g⟩
  have hline : S (fun p => x (p.1, t, p.2)) = S (fun p => y (p.1, t, p.2)) := by
    funext ⟨v, a⟩
    exact congrFun h (v, t, a)
  exact congrFun (hS hline) (u, g)

private theorem injective_rightLine {U V T : Type} (S : Line U G →ₗ[Bit] Line V G)
    (hS : Function.Injective S) : Function.Injective (rightLine (A := T) S) := by
  intro x y h
  funext ⟨t, u, g⟩
  have hline : S (fun p => x (t, p.1, p.2)) = S (fun p => y (t, p.1, p.2)) := by
    funext ⟨v, a⟩
    exact congrFun h (t, v, a)
  exact congrFun (hS hline) (u, g)

variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)

theorem nativeXChecks_surjective_of_disjoint
    (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (hL : ∀ i, Function.Surjective (L.leftEndpoint H i))
    (hd : Disjoint (xTerm (L.leftEndpoint H false) (R.rightEndpoint J false))
      (xTerm (L.leftEndpoint H true) (R.rightEndpoint J true))) :
    Function.Surjective (nativeXChecks L R H J KB) := by
  classical
  apply transpose_surjective_of_injective
  apply joinCorners_injective
  · intro i
    exact (injective_leftLine _ (transpose_injective_of_surjective _ (hL i))).comp
      (injective_rightLine _ (kernelLineLift_injective J.mulVecLin KB (R.rightOrientation i)))
  · rw [range_xCornerSynthesis, range_xCornerSynthesis]
    exact hd

theorem nativeZChecks_surjective_of_disjoint
    (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (hR : ∀ i, Function.Surjective (R.rightEndpoint J i))
    (hd : Disjoint (zTerm (L.leftEndpoint H true) (R.rightEndpoint J false))
      (zTerm (L.leftEndpoint H false) (R.rightEndpoint J true))) :
    Function.Surjective (nativeZChecks L R H J KA) := by
  classical
  apply transpose_surjective_of_injective
  apply joinCorners_injective
  · intro i
    exact (injective_rightLine _ (transpose_injective_of_surjective _ (hR i))).comp
      (injective_leftLine _ (kernelLineLift_injective H.mulVecLin KA (L.leftOrientation (!i))))
  · rw [range_zCornerSynthesis, range_zCornerSynthesis]
    exact hd

end LiteralIndependence

end

end QLDPCEncoding
