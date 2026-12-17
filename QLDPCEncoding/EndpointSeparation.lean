import QLDPCEncoding.IdentifiedEndpoints

/-! Theorem 2. Complete the stacked minor by identity rows off the pivot.
The only algebra hypothesis used is entrywise cross-commutation with transposes. -/
namespace QLDPCEncoding.EndpointSeparation
noncomputable section
open SeparatedEndpoints QEC.Coding
variable {A B C D G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]
  [DecidableEq A] [DecidableEq B]

abbrev Blocks (A C G : Type) := Bool → C → A → Module.End Bit (Bits G)

variable (T : Blocks A C G) (p : Bool × C ↪ A)

/-- Trivial kernel for the stacked map restricted to the chosen block columns. -/
def Minor : Prop :=
  ∀ x : Line A G, (∀ a ∉ Set.range p, ∀ g, x (a,g) = 0) →
    (∀ i, blockLine (T i) x = 0) → x = 0

open Classical in
def rows (a b : A) : Module.End Bit (Bits G) :=
  if h : a ∈ Set.range p then T h.choose.1 h.choose.2 b
  else if b = a then 1 else 0

omit [Fintype G] in
theorem pivot (i : Bool) (c : C) (x : Line A G) (g : G) :
    blockLine (rows T p) x (p (i,c),g) = blockLine (T i) x (c,g) := by
  have h : p (i,c) ∈ Set.range p := ⟨_, rfl⟩
  have he : h.choose = (i,c) := p.injective h.choose_spec
  simp only [blockLine, LinearMap.coe_mk, AddHom.coe_mk, rows, dif_pos h, he]

omit [Fintype G] in
theorem free (a : A) (h : a ∉ Set.range p) (x : Line A G) (g : G) :
    blockLine (rows T p) x (a,g) = x (a,g) := by
  change (∑ b, rows T p a b (fun j => x (b,j)) g) = _
  rw [Finset.sum_eq_single a]
  · simp only [rows, dif_neg h, if_true, Module.End.one_apply]
  · intro b _ hb
    simp only [rows, dif_neg h, if_neg hb, LinearMap.zero_apply, Pi.zero_apply]
  · simp

theorem separate (hm : Minor T p) :
    ∃ S : IdentifiedEndpoints (fun i => blockLine (T i)),
      S.separated.changeOfBasis.symm.toLinearMap = blockLine (rows T p) := by
  let M := blockLine (rows T p)
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    apply hm x
    · intro a ha g
      exact (free T p a ha x g).symm.trans (congrFun hx _)
    · intro i
      funext ⟨c,g⟩
      exact (pivot T p i c x g).symm.trans (congrFun hx _)
  let E := LinearEquiv.ofBijective M (Finite.injective_iff_bijective.mp hi)
  have he (x : Line A G) : M (E.symm x) = x := E.apply_symm_apply x
  refine ⟨identifyEndpoints _ p E.symm ?_ ?_, rfl⟩
  · intro i x c g
    exact (pivot T p i c _ g).symm.trans (congrFun (he x) _)
  · intro a ha x g
    exact (free T p a ha _ g).symm.trans (congrFun (he x) _)

omit [Fintype A] [Fintype G] in
private theorem casesRow (a b : A) :
    rows T p a b = 0 ∨ rows T p a b = 1 ∨ ∃ i c, rows T p a b = T i c b := by
  unfold rows
  split
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  · split <;> simp

variable (S : Blocks B D G) (q : Bool × D ↪ B)

omit [Fintype C] [Fintype G] [DecidableEq A] in
private theorem relabeled {X : Type} (e : C ≃ X) (i : Bool) :
    (relabelLine (G := G) e).toLinearMap.comp (blockLine (T i)) =
      blockLine (fun x => T i (e.symm x)) := by
  apply LinearMap.ext
  intro x
  funext ⟨a,g⟩
  rfl

omit [DecidableEq A] in
private theorem transpose_blockLine (T : C → A → Module.End Bit (Bits G)) :
    transpose (blockLine T) = blockLine (fun a c => transpose (T c a)) := by
  apply transpose_eq
  intro y x
  change (∑ p : A × G, (∑ c, transpose (T c p.1) (fun h => y (c, h)) p.2) * x p) =
    ∑ p : C × G, y p * ∑ a, T p.1 a (fun h => x (a, h)) p.2
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ c, ∑ g, transpose (T c a) (fun h => y (c, h)) g * x (a, g) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ c, ∑ g, y (c, g) * T c a (fun h => x (a, h)) g := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      exact wordPairing_wordLinearMapTranspose (T c a) (fun h => y (c, h)) (fun h => x (a, h))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
private theorem invComm (L : Module.End Bit (Bits (Face A B G)))
    (R : Line B G ≃ₗ[Bit] Line B G)
    (h : L.comp (rightLine (transpose R.symm.toLinearMap)) =
      (rightLine (transpose R.symm.toLinearMap)).comp L) :
    L.comp (rightLine (transpose R.toLinearMap)) =
      (rightLine (transpose R.toLinearMap)).comp L := by
  let E := rightEquiv (A := A) (transposeEquiv R)
  change L.comp E.symm.toLinearMap = E.symm.toLinearMap.comp L at h
  change L.comp E.toLinearMap = E.toLinearMap.comp L
  apply LinearMap.ext
  intro x
  apply E.symm.injective
  have hx : L (E.symm (E x)) = E.symm (L (E x)) := LinearMap.congr_fun h (E x)
  simpa using hx.symm

set_option maxHeartbeats 1200000 in
theorem separation (ht : Minor T p) (hs : Minor S q)
    (hx : ∀ i c a j d b, Commute (transpose (T i c a)) (S j d b))
    (hz : ∀ i c a j d b, Commute (T i c a) (transpose (S j d b))) :
    ∃ (L : IdentifiedEndpoints (fun i => blockLine (T i)))
      (R : IdentifiedEndpoints (fun i => blockLine (S i))),
      CrossCommute L.separated R.separated := by
  obtain ⟨L,hL⟩ := separate T p ht
  obtain ⟨R,hR⟩ := separate S q hs
  have t0 : transpose (0 : Module.End Bit (Bits G)) = 0 := by
    apply transpose_eq
    intro y x
    simp [QEC.Coding.wordPairing_apply]
  have t1 : transpose (1 : Module.End Bit (Bits G)) = 1 := transpose_id
  have cr (i : Bool) (c : C) (a : A) (b b' : B) :
      Commute (T i c a) (transpose (rows S q b b')) := by
    rcases casesRow S q b b' with he | he | ⟨j,d,he⟩
    · rw [he,t0]; exact Commute.zero_right _
    · rw [he,t1]; exact Commute.one_right _
    · rw [he]; exact hz _ _ _ _ _ _
  refine ⟨L,R,?_⟩
  constructor
  · intro i
    rw [hR, L.endpoint_eq, relabeled, transpose_blockLine]
    symm
    apply blockLine_left_right_commute
    intro c a b b'
    rcases casesRow S q b b' with he | he | ⟨j,d,he⟩
    · rw [he]; exact Commute.zero_right _
    · rw [he]; exact Commute.one_right _
    · rw [he]; exact hx _ _ _ _ _ _
  · intro i
    rw [hL, R.endpoint_eq, relabeled, transpose_blockLine]
    apply blockLine_left_right_commute
    intro a a' d b
    rcases casesRow T p a a' with he | he | ⟨j,c,he⟩
    · rw [he]; exact Commute.zero_left _
    · rw [he]; exact Commute.one_left _
    · rw [he]; exact hz _ _ _ _ _ _
  · apply invComm
    rw [hL,hR,transpose_blockLine]
    apply blockLine_left_right_commute
    intro a a' b b'
    rcases casesRow T p a a' with he | he | ⟨j,c,he⟩
    · rw [he]; exact Commute.zero_left _
    · rw [he]; exact Commute.one_left _
    · rw [he]; exact cr _ _ _ _ _

local instance {ι : Type} [Finite ι] (U V : Set ι) : Fintype (FreeSites U V) :=
  Fintype.ofFinite _

set_option maxHeartbeats 1500000 in
/-- The physical endpoint summands, both transported check spaces, the
logical dimension and the image of the coherent initializer (5.5–5.7). -/
theorem endpointSeparation [DecidableEq G] (ht : Minor T p) (hs : Minor S q)
    (hx : ∀ i c a j d b, Commute (transpose (T i c a)) (S j d b))
    (hz : ∀ i c a j d b, Commute (T i c a) (transpose (S j d b))) :
    ∃ (L : SeparatedEndpoints A G) (R : SeparatedEndpoints B G) (h : CrossCommute L R),
      xSpace L R = xTerm (blockLine (T false)) (blockLine (S false)) ⊔
        xTerm (blockLine (T true)) (blockLine (S true)) ∧
      zSpace L R = zTerm (blockLine (T true)) (blockLine (S false)) ⊔
        zTerm (blockLine (T false)) (blockLine (S true)) ∧
      (xSpace L R).map (normalizer L R).toLinearMap = supportedOn (xFixed L R) ∧
      (zSpace L R).map (transpose (normalizer L R).symm.toLinearMap) = supportedOn (zFixed L R) ∧
      Nat.card (FreeSites (xFixed L R) (zFixed L R)) =
        (Fintype.card A - 2 * Fintype.card C) * (Fintype.card B - 2 * Fintype.card D) *
          Fintype.card G ∧
      LinearMap.range (encode L R).toLinearMap = (nativeCode L R h).carrier := by
  obtain ⟨L,R,h⟩ := separation T p S q ht hs hx hz
  refine ⟨L.separated, R.separated, h, ?_, ?_, normalizes_x _ _ h, normalizes_z _ _ h,
    card_freeSites _ _ _ _ L.separated.disjoint R.separated.disjoint
      (L.card_pivot false) (L.card_pivot true) (R.card_pivot false) (R.card_pivot true),
    encode_range _ _ h⟩
  · simp only [xSpace, L.endpoint_eq, R.endpoint_eq, xTerm_relabel]
  · simp only [zSpace, L.endpoint_eq, R.endpoint_eq, zTerm_relabel]

end
end QLDPCEncoding.EndpointSeparation
