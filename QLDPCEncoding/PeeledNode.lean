import QLDPCEncoding.RecursiveChildren
import QLDPCEncoding.Peel
import QLDPCEncoding.OrderedSites

/-! Splitting a capped polynomial into all of its peeled degree classes
and evaluating the peeled variables after the suffix tables return. -/
namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset
variable {P U : Type} [Fintype P] (k : ℕ)

abbrev Degree (P : Type) [Fintype P] (k : ℕ) := Fin (min (Fintype.card P) k + 1)
abbrev DegreeRow (P : Type) [Fintype P] (k : ℕ) (i : Degree P k) :=
  {a : Finset P // a.card = i.val}
abbrev RowInput (P U : Type) [Fintype P] (k : ℕ) (i : Degree P k) :=
  Σ _ : Active U (k-i.val), DegreeRow P k i
abbrev RowOutput (P U : Type) [Fintype P] (k : ℕ) (i : Degree P k) :=
  DegreeRow P k i × Finset U

def degreeOf (s : Finset P) (hs : s.card ≤ k) : Degree P k :=
  ⟨s.card,Nat.lt_succ_of_le (le_min (card_le_univ s) hs)⟩

def toInput (s : Active (P ⊕ U) k) : Σ i, RowInput P U k i := by
  have h : s.val.toLeft.card + s.val.toRight.card ≤ k :=
    card_toLeft_add_card_toRight.le.trans s.property
  let i := degreeOf k s.val.toLeft (by omega)
  exact ⟨i,⟨s.val.toRight,by change _ ≤ k - s.val.toLeft.card; omega⟩,
    ⟨s.val.toLeft,rfl⟩⟩

def fromInput (t : Σ i, RowInput P U k i) : Active (P ⊕ U) k := by
  obtain ⟨i,s,a⟩ := t
  refine ⟨a.val.disjSum s.val,?_⟩
  rw [card_disjSum,a.property]
  have hi := i.isLt
  have hs := s.property
  omega

theorem inputExt (x y : Σ i, RowInput P U k i)
    (hs : x.2.1.val = y.2.1.val) (ha : x.2.2.val = y.2.2.val) : x = y := by
  obtain ⟨i,⟨s,h⟩,⟨a,ha'⟩⟩ := x
  obtain ⟨j,⟨t,g⟩,⟨b,hb'⟩⟩ := y
  change s = t at hs
  change a = b at ha
  subst t b
  have : i = j := Fin.ext (ha'.symm.trans hb')
  subst j
  rfl

/-- There are no fictitious coefficients for groups of negative cap. -/
def inputOrder : Active (P ⊕ U) k ≃ Σ i, RowInput P U k i where
  toFun := toInput k
  invFun := fromInput k
  left_inv _ := Subtype.ext toLeft_disjSum_toRight
  right_inv t := by
    apply inputExt
    · exact toRight_disjSum
    · exact toLeft_disjSum

def rowAddress : (Σ i, RowOutput P U k i) ↪ Finset U × Finset P where
  toFun t := (t.2.2,t.2.1.val)
  inj' := by
    rintro ⟨i,⟨a,ha⟩,s⟩ ⟨j,⟨b,hb⟩,t⟩ h
    change (s,a) = (t,b) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have : i = j := Fin.ext (ha.symm.trans hb)
    subst j
    rfl

def classMap (i : Degree P k) : Bits (RowInput P U k i) →ₗ[Bit] Bits (RowOutput P U k i) :=
  evaluateRows (k-i.val)

def unpack (y : Bits (Σ i, RowOutput P U k i)) (p : Finset U × Finset P) : Bit :=
  if h : p.2.card ≤ k then y ⟨degreeOf k p.2 h,⟨p.2,rfl⟩,p.1⟩ else 0

theorem unpackAt (y : Bits (Σ i, RowOutput P U k i)) :
    unpack k y ∘ rowAddress k = y := by
  funext p
  obtain ⟨⟨i,hi⟩,⟨a,ha⟩,s⟩ := p
  change a.card = i at ha
  subst i
  have h : a.card ≤ k := by omega
  change unpack k y (s,a) = _
  simp only [unpack,dif_pos h]
  rfl

theorem unpackOff (y : Bits (Σ i, RowOutput P U k i)) (p : Finset U × Finset P)
    (h : p ∉ Set.range (rowAddress k)) : unpack k y p = 0 := by
  apply dif_neg
  intro hp
  exact h ⟨⟨degreeOf k p.2 hp,⟨p.2,rfl⟩,p.1⟩,rfl⟩

def fullCoeffs (x : Bits (Active U k)) (S : Finset U) : Bit :=
  if h : S.card ≤ k then x ⟨S,h⟩ else 0

theorem evalFull (x : Bits (Active U k)) (s : Finset U) :
    eval U k x s = ∑ t ∈ s.powerset, fullCoeffs k x t := by
  simp only [eval,LinearMap.pi_apply,LinearMap.sum_apply]
  apply sum_congr rfl
  intro t _
  unfold fullCoeffs
  split <;> rfl

theorem classRun (x : Bits (Active (P ⊕ U) k)) (s : Finset U) (a : Finset P) :
    unpack k (CleanAddition.blockMap (classMap (P := P) (U := U) k)
      (x ∘ (inputOrder k).symm)) (s,a) =
      ∑ b ∈ s.powerset, fullCoeffs k x (a.disjSum b) := by
  by_cases h : a.card ≤ k
  · rw [unpack,dif_pos h]
    let i := degreeOf k a h
    let y : Bits (RowInput P U k i) := fun z => x (fromInput k ⟨i,z⟩)
    change (∑ b ∈ s.powerset, expandRows (k-i.val) y b ⟨a,rfl⟩) = _
    apply sum_congr rfl
    intro b _
    have he : i.val = a.card := rfl
    by_cases hb : b.card ≤ k-i.val
    · rw [expandRows,dif_pos hb,fullCoeffs,dif_pos (by rw [card_disjSum]; omega)]
      rfl
    · rw [expandRows,dif_neg hb,fullCoeffs,dif_neg (by rw [card_disjSum]; omega)]
      rfl
  · rw [unpack,dif_neg h]
    symm
    exact sum_eq_zero (fun b _ => dif_neg (by rw [card_disjSum]; omega))

variable [Fintype U] [DecidableEq U] [DecidableEq P]

def prefixLayers (po : Fin (Fintype.card P) ≃ P) :=
  CNOT.embedLayers po.finsetCongr.toEmbedding
    (TailEvaluation.numberedTransform (Fintype.card P))

def peeledRows (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U) :=
  CNOT.parallelOn (subsets vo) (prefixLayers po)

theorem prefixRun (po : Fin (Fintype.card P) ≃ P) (v : Bits (Finset P)) (s : Finset P) :
    CNOT.run (prefixLayers po).flatten v s = ∑ t ∈ s.powerset, v t := by
  obtain ⟨a,rfl⟩ := po.finsetCongr.surjective s
  have he := congrFun (CNOT.run_embedLayers_equiv po.finsetCongr
    (TailEvaluation.numberedTransform _) v) a
  rw [(TailEvaluation.numberedTransform_spec _).2.2.2,TailEvaluation.fullRun] at he
  rw [Equiv.finsetCongr_apply,mappedSubsets,sum_map]
  exact he

/-- Recombination ends with one parallel in-place subset transform on
the peeled variables. All absent rows remain zero until that transform. -/
theorem peeledCircuit (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U) :
    ∃ A : TableProgram (Finset U × Finset P),
      A.layers = peeledRows po vo ∧ A.depth = Fintype.card P ∧
      A.gates ≤ Fintype.card P * 2^(Fintype.card U + Fintype.card P) ∧
      ∀ x : Bits (Active (P ⊕ U) k),
        let y := CleanAddition.blockMap (classMap (P := P) (U := U) k)
          (x ∘ (inputOrder k).symm)
        ∀ (s : Finset U) (a : Finset P),
          A.run (unpack k y) (s,a) = eval (P ⊕ U) k x (a.disjSum s) := by
  obtain ⟨hv,hd,hg,_⟩ := TailEvaluation.numberedTransform_spec (Fintype.card P)
  obtain ⟨hn,ha,hl⟩ := subsets_spec vo
  let A : TableProgram (Finset U × Finset P) :=
    ⟨peeledRows po vo,CNOT.parallelOn_valid _ hn (CNOT.embedLayers_valid _ hv)⟩
  refine ⟨A,rfl,?_,?_,?_⟩
  · simp only [TableProgram.depth,A,peeledRows,CNOT.parallelOn_depth,prefixLayers,
      CNOT.embedLayers_depth,hd]
  · change (peeledRows po vo).flatten.length ≤ _
    rw [peeledRows,CNOT.parallelOn_gateCount,hl,prefixLayers,CNOT.embedLayers_gateCount,
      pow_add,mul_left_comm]
    exact Nat.mul_le_mul_left _ hg
  intro x y s a
  have run := congrFun (CNOT.run_parallelOn _ hn ha (prefixLayers po) (unpack k y) s) a
  rw [prefixRun] at run
  rw [evalFull,TailEvaluation.peel]
  exact run.trans (sum_congr rfl (fun t _ => classRun k x s t))

end
end QLDPCEncoding.AdditiveFFT
