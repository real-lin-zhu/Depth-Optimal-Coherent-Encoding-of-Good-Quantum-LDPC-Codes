import QLDPCEncoding.AddressRecipe
import QLDPCEncoding.OrderedNativeChecks

namespace QLDPCEncoding.AddressLevel
open OrderedNativeChecks NativeCheckEmission QEC.Coding

variable {A G X C D : Type} {a r f b n m : ℕ}

def faceOrder (labels : Fin a ≃ A) (B : AddressLevel A) :
    Fin (a*(a*B.n)) ≃ Face A A B.X :=
  finProdFinEquiv.symm.trans (labels.prodCongr
    (finProdFinEquiv.symm.trans (labels.prodCongr B.order)))

abbrev Incidences (m n : ℕ) := List (Fin m × List (Fin n))

def indices (checks : Fin m ≃ Bool × Face C D X) (wires : Fin n ≃ Face A A X)
    (xs : List ((Bool × Face C D X) × List (Face A A X))) : Incidences m n :=
  xs.map fun p => (checks.symm p.1,p.2.map wires.symm)

/-- Every row is present exactly once, its wire list has no repetitions
and it is precisely the nonzero support of the signed CSS parity row. -/
def ExactRows {Y W : Type} (checks : Fin m ≃ Y) (wires : Fin n ≃ W)
    (xs : Incidences m n) (entry : Y → W → Bit) : Prop :=
  (xs.map Prod.fst).Nodup ∧ (∀ i, ∃ s, (i,s) ∈ xs) ∧
    ∀ i s, (i,s) ∈ xs → s.Nodup ∧ ∀ j, j ∈ s ↔ entry (checks i) (wires j) ≠ 0

def decodeOrder (e : X ≃ G) (A D : Type) : Face A D X ≃ Face A D G :=
  (Equiv.refl A).prodCongr ((Equiv.refl D).prodCongr e)

theorem exact_indices (checks : Fin m ≃ Bool × Face C D X) (wires : Fin n ≃ Face A A X)
    (e : X ≃ G) (xs : List ((Bool × Face C D X) × List (Face A A X)))
    (entry : Bool × Face C D G → Face A A G → Bit)
    (h : MatchesChecks e xs entry) :
    ExactRows (checks.trans ((Equiv.refl Bool).prodCongr (decodeOrder e C D)))
      (wires.trans (decodeOrder e A A)) (indices checks wires xs) entry := by
  obtain ⟨hn,ha,hx⟩ := h
  refine ⟨?_,?_,?_⟩
  · simpa only [indices,List.map_map,Function.comp_def] using hn.map checks.symm.injective
  · intro i
    obtain ⟨s,hs⟩ := ha (checks i)
    exact ⟨s.map wires.symm,List.mem_map.mpr ⟨(checks i,s),hs,by simp⟩⟩
  · intro i s hs
    obtain ⟨⟨p,t⟩,hp,he⟩ := List.mem_map.mp hs
    cases he
    obtain ⟨ht,hm⟩ := hx p t hp
    refine ⟨ht.map wires.symm.injective,fun j => ?_⟩
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    change j ∈ t.map wires.symm ↔ entry (decodeIndex e p) (decodeFace e (wires j)) ≠ 0
    rw [← hm]
    have hinj : Function.Injective (decodeFace (A := A) (B := A) e) :=
      (decodeOrder e A A).injective
    simp only [List.mem_map,hinj.eq_iff,Equiv.symm_apply_eq]

variable (B : AddressLevel A) (labels : Fin a ≃ A) (flip : A → A)
    (H J : Matrix (Fin r) A Bit)

def xRecords (V : Fin f → Bits A) :=
  indices (checkOrder (Equiv.refl (Fin r)) (Equiv.refl (Fin f)) B.order) (faceOrder labels B)
    (emitX B.ops.mul B.label B.label flip flip labels labels
      (Equiv.refl _) (Equiv.refl _) B.order H V)

def zRecords (U : Fin b → Bits A) :=
  indices (checkOrder (Equiv.refl (Fin b)) (Equiv.refl (Fin r)) B.order) (faceOrder labels B)
    (emitZ B.ops.mul B.label B.label flip flip labels labels
      (Equiv.refl _) (Equiv.refl _) B.order U J)

variable [Group G] [Fintype G] [DecidableEq G] [Fintype A]
    (L : PairedLabels A G)
    (U : Module.Basis (Fin b) Bit H.mulVecLin.ker)
    (V : Module.Basis (Fin f) Bit J.mulVecLin.ker)

def CheckListing : Prop :=
  ∃ (wires : Fin (a*(a*B.n)) ≃ Face A A G)
    (x : Fin (2*(r*(f*B.n))) ≃ Bool × Face (Fin r) (Fin f) G)
    (z : Fin (2*(b*(r*B.n))) ≃ Bool × Face (Fin b) (Fin r) G),
    ExactRows x wires (xRecords B labels flip H (fun i => (V i).val))
      (parityCheckRow (nativeXChecks L L H J V)) ∧
    ExactRows z wires (zRecords B labels flip J (fun i => (U i).val))
      (parityCheckRow (nativeZChecks L L H J U))

theorem checks (h : B.Represents L.generator) (hf : flip = L.inverse) :
    CheckListing B labels flip H J L U V := by
  obtain ⟨e,ho,hg⟩ := h
  subst flip
  have hx := emitX_spec B.ops.mul B.label B.label labels labels L L e ho.mul hg hg
    H J V (Equiv.refl _) (Equiv.refl _) B.order
  have hz := emitZ_spec B.ops.mul B.label B.label labels labels L L e ho.mul hg hg
    H J U (Equiv.refl _) (Equiv.refl _) B.order
  exact ⟨_,_,_,exact_indices _ _ e _ _ hx,exact_indices _ _ e _ _ hz⟩

variable {Y : ℕ → Type} [∀ t, Group (Y t)] [∀ t, Fintype (Y t)]

/-- The truncation level is the only varying input. Both sectors share
one face numbering. The local coefficient arrays, inverse permutation,
label order and recipe are fixed before quantifying over the level. -/
def Listed (L' : ∀ t, PairedLabels A (Y t)) (height : ℕ) : Prop :=
  ∃ (R : Recipe A) (as : Fin (Fintype.card A) ≃ A) (rev : A → A), R.height = height ∧ R.Sound ∧
    ∀ t : ℕ, let _ : DecidableEq (Y t) := Classical.decEq _
             ∃ Z, R.run t = some Z ∧ Z.Represents (L' t).generator ∧
               CheckListing Z as rev H J (L' t) U V ∧ R.Bounded t Z

theorem Generated.listed (L' : ∀ t, PairedLabels A (Y t)) {height : ℕ}
    (gen : Generated (H := Y) (fun t => (L' t).generator) height)
    (hf : ∀ t, (L' t).inverse = (L' 0).inverse) :
    Listed H J U V L' height := by
  obtain ⟨R,hr,hs,h⟩ := gen
  refine ⟨R,(Fintype.equivFin A).symm,(L' 0).inverse,hr,hs,fun t => ?_⟩
  obtain ⟨Z,hZ,hg,hcost⟩ := h t
  let _ : DecidableEq (Y t) := Classical.decEq _
  exact ⟨Z,hZ,hg,checks _ _ _ _ _ _ _ _ hg (by rw [hf t]),hcost⟩

end QLDPCEncoding.AddressLevel
