import QLDPCEncoding.BorrowedReadout
import QLDPCEncoding.AugmentationTrial

/-! A physical CNOT implementation of (5.13). All costs refer to emitted
layers, including uncomputation. The tail solvers are parameters. -/
namespace QLDPCEncoding.FastLine
open DegreeCorrection
noncomputable section

structure Cost where
  gates : ℕ
  depth : ℕ
  work : ℕ

def Cost.plus (a b : Cost) : Cost :=
  ⟨a.gates + b.gates, a.depth + b.depth, a.work + b.work⟩

def Cost.thenDo (a b : Cost) (n : ℕ) : Cost :=
  ⟨2*a.gates + b.gates, 2*a.depth + b.depth, n + (a.work + b.work)⟩

def Cost.power (a : Cost) (n z : ℕ) : Cost :=
  ⟨4*(z*a.gates) + 4*n, 4*(z*a.depth) + 4, n + (n + a.work)⟩

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Endomorphism (I : Type) := Module.End Bit (Bits I)

def Implements (T : Endomorphism I) (c : Cost) : Prop :=
  ∃ (W : Type) (_fw : Fintype W) (_dw : DecidableEq W) (A : CleanAddition T W),
    A.layers.flatten.length ≤ c.gates ∧ A.layers.length ≤ c.depth ∧ Fintype.card W ≤ c.work

variable {T S : Endomorphism I} {a b : Cost}

theorem Implements.thenDo (ha : Implements T a) (hb : Implements S b) :
    Implements (S * T) (a.thenDo b (Fintype.card I)) := by
  obtain ⟨U,_,_,A,hg,hd,hw⟩ := ha
  obtain ⟨V,_,_,B,hg',hd',hw'⟩ := hb
  refine ⟨I ⊕ U ⊕ V, inferInstance, inferInstance, A.compose B, ?_, ?_, ?_⟩
  · rw [(A.compose_resources B).1]; exact Nat.add_le_add (Nat.mul_le_mul_left 2 hg) hg'
  · rw [(A.compose_resources B).2]; exact Nat.add_le_add (Nat.mul_le_mul_left 2 hd) hd'
  · rw [Fintype.card_sum,Fintype.card_sum]
    exact Nat.add_le_add_left (Nat.add_le_add hw hw') _

def copyCost (n : ℕ) : Cost := ⟨n,1,0⟩

theorem copy : Implements (1 : Endomorphism I) (copyCost (Fintype.card I)) := by
  have hv : CNOT.ValidLayers ([] : List (List (CNOT (I ⊕ Empty)))) := by simp [CNOT.ValidLayers]
  have hr : ∀ x : Bits I, CNOT.run ([] : List (List (CNOT (I ⊕ Empty)))).flatten
      (Sum.elim x 0) = Sum.elim ((1 : Endomorphism I) x) 0 := fun _ => rfl
  refine ⟨Empty, inferInstance, inferInstance, CleanAddition.ofInPlace 1 [] hv hr, ?_, ?_, by simp [copyCost]⟩
  · rw [(CleanAddition.ofInPlace_resources 1 [] hv hr).1]; simp [copyCost]
  · rw [(CleanAddition.ofInPlace_resources 1 [] hv hr).2]; simp [copyCost]

def correctionCost (n : ℕ) (u l p h : Cost) : Cost :=
  let w := (copyCost n).plus (l.thenDo u n)
  let v := w.thenDo p n
  let e := w.plus (v.thenDo u n)
  (l.plus v).plus (e.thenDo h n)

/-- Exact resource polynomials of the composed schedules. In particular
the number of banks is independent of the trial length. -/
theorem firstCost (n p z : ℕ) (u l h : Cost) :
    correctionCost n u l (u.power n (p*z)) h =
    ⟨32*n + 25*l.gates + (14+20*p*z)*u.gates + h.gates,
     32 + 25*l.depth + (14+20*p*z)*u.depth + h.depth,
     11*n + 4*l.work + 6*u.work + h.work⟩ := by
  simp only [correctionCost,copyCost,Cost.plus,Cost.thenDo,Cost.power,Cost.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem recursiveCost (n z : ℕ) (u b l h : Cost) :
    correctionCost n u l (((b.thenDo u n).power n z).thenDo b n) h =
    ⟨52*n + 25*l.gates + (14+40*z)*u.gates + (5+80*z)*b.gates + h.gates,
     52 + 25*l.depth + (14+40*z)*u.depth + (5+80*z)*b.depth + h.depth,
     15*n + 4*l.work + 6*u.work + 4*b.work + h.work⟩ := by
  simp only [correctionCost,copyCost,Cost.plus,Cost.thenDo,Cost.power,Cost.mk.injEq]
  constructor
  · ring
  constructor <;> ring

section Matrices
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def sparseCost (M : Matrix I I (MonoidAlgebra Bit G)) : Cost :=
  ⟨(translationTerms M).length * Fintype.card G, (translationTerms M).length, 0⟩

/-- One matching per translation term, independently of the address count. -/
theorem sparse (M : Matrix I I (MonoidAlgebra Bit G)) :
    Implements (regularLine M) (sparseCost M) := by
  let J := I × G
  let place : GatePlacement J J (J ⊕ J) :=
    ⟨⟨Sum.inl,Sum.inl_injective⟩,⟨Sum.inr,Sum.inr_injective⟩,fun _ _ => Sum.inl_ne_inr⟩
  let layers := translationLayers (translationTerms M)
  have hl : layers.linear = regularLine M := by
    rw [show layers = translationLayers (translationTerms M) from rfl,
      translationLayers_regularLine,sum_translationTerms_matrix]
  have hv := place.emitLayers_valid layers
  have hr (x y : Bits J) : CNOT.run (place.emitLayers layers).flatten (Sum.elim x y) =
      Sum.elim x (y + regularLine M x) := by
    funext p
    cases p with
    | inl i => exact place.run_emitLayers_off _ _ _ fun _ => Sum.inr_ne_inl
    | inr i =>
      change CNOT.run _ _ (place.target i) = _
      rw [place.run_emitLayers_target,hl]
      rfl
  have he := CleanAddition.ofTwoRegisters_resources (T := regularLine M) _ hv hr
  refine ⟨Empty,inferInstance,inferInstance,
    CleanAddition.ofTwoRegisters (T := regularLine M) _ hv hr, ?_, ?_, by simp [sparseCost]⟩
  · rw [he.1,GatePlacement.emitLayers_size]
    exact (translationLayers_gateCount _).le
  · rw [he.2,GatePlacement.emitLayers_length]
    exact (translationLayers_length _).le

omit [Fintype I] in
theorem Implements.renumber {J : Type} [DecidableEq J] (ha : Implements T a)
    (e : I ≃ J) (R : Endomorphism J) (he : ∀ (x : Bits J) i, R x (e i) = T (x ∘ e) i) :
    Implements R a := by
  obtain ⟨W,_,_,A,hg,hd,hw⟩ := ha
  have h : R = (LinearEquiv.funCongrLeft Bit Bit e.symm).toLinearMap.comp
      (T.comp (LinearEquiv.funCongrLeft Bit Bit e).toLinearMap) := by
    apply LinearMap.ext
    intro x
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change R x (e i) = T (x ∘ e) (e.symm (e i))
    rw [e.symm_apply_apply,he]
  rw [h]
  exact ⟨W,inferInstance,inferInstance,A.reindex e e,
    (A.reindex_resources e e).1.le.trans hg,(A.reindex_resources e e).2.le.trans hd,hw⟩

variable (E : Subgroup G)
local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _

def regroup : (I × (G ⧸ E)) × E ≃ I × G :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl I).prodCongr (cosetAddressEquiv E))

omit [DecidableEq G] in
theorem regroup_apply (M : Matrix I I (MonoidAlgebra Bit G)) (x : Line I G)
    (p : (I × (G ⧸ E)) × E) :
    regularLine M x (regroup E p) =
    regularLine (expandedRegular E M) (x ∘ regroup E) p := by
  rcases p with ⟨⟨i,q⟩,u⟩
  change (cosetCoefficients E (∑ j, M i j * lineOfCoefficients.symm x j) q).coeff u =
    (∑ p : I × (G ⧸ E), cosetRegular E (M i p.1) q p.2 *
      lineOfCoefficients.symm (x ∘ regroup E) p).coeff u
  have he (j : I) (r : G ⧸ E) : lineOfCoefficients.symm (x ∘ regroup E) (j,r) =
      cosetCoefficients E (lineOfCoefficients.symm x j) r := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    rfl
  simp only [map_sum,Finset.sum_apply,Fintype.sum_prod_type,he,cosetCoefficients_mul,
    Matrix.mulVec,dotProduct]

end Matrices
end
end QLDPCEncoding.FastLine
