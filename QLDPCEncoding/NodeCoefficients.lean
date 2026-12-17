import QLDPCEncoding.NodePlan

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

variable {U R P : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {r p k m L : ℕ} {D : ℝ}

/-- For a direct leaf store its coefficients for later simultaneous
evaluation. For a continuing group store the newly formed coefficients. -/
def Request.inputs : Request U R r p → Index
  | .leaf => ⟨Σ _ : Active U r, R⟩
  | .more s => ⟨ChildCoeffs s.assign s.shared.carrier r⟩

def Request.temp : Request U R r p → Index
  | .leaf => ⟨Empty⟩
  | .more s => ⟨CoeffWork s.assign s.shared.carrier r p⟩

def Request.prepare (q : Request U R r p) :
    Bits (Σ _ : Active U r, R) →ₗ[Bit] Bits q.inputs.carrier :=
  match q with
  | .leaf => LinearMap.id
  | .more s => s.F

def Request.evaluate (q : Request U R r p) :
    Bits q.inputs.carrier →ₗ[Bit] Bits q.bank.carrier :=
  match q with
  | .leaf => evaluateRows r
  | .more s => childEval s.assign r

theorem Request.factor (q : Request U R r p) : q.evaluate.comp q.prepare = q.result := by
  cases q <;> rfl

def coefficientFactor (p : ℕ) := (12*p+12)*(2^p)^2

def Request.preLayers (ord : RowOrders U R) (q : Request U R r p) :
    List (List (CNOT (AdditionWires (Σ _ : Active U r, R) q.inputs.carrier q.temp.carrier))) :=
  match q with
  | .leaf => copyRows (coefficientOrder ord r)
  | .more s => s.source.layers s.assign r

theorem Request.generate [Nonempty R] (ord : RowOrders U R) (q : Request U R r p) :
    let n := Fintype.card (Σ _ : Active U r, R)
    ∃ A : CleanAddition q.prepare q.temp.carrier,
      A.layers.length ≤ 12*p+12 ∧
      A.layers.flatten.length ≤ n * coefficientFactor p ∧
      Fintype.card q.temp.carrier ≤ n * coefficientFactor p ∧
      A.layers = q.preLayers ord := by
  intro n
  have hn : Fintype.card (Active U r) ≤ n := by
    unfold n
    rw [Fintype.card_sigma,sum_const,card_univ,smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  cases q with
  | leaf =>
    obtain ⟨A,hd,hg,he⟩ := copyLeaf (coefficientOrder ord r)
    exact ⟨A,hd.le.trans (by omega),hg.le.trans (Nat.le_mul_of_pos_right _
      (by unfold coefficientFactor; positivity)),Nat.zero_le _,he⟩
  | more s =>
    refine ⟨s.A,s.depth.le,s.gates.trans (Nat.mul_le_mul_right _ hn),
      s.space.trans (Nat.mul_le_mul hn ?_),s.compiled⟩
    exact Nat.mul_le_mul_right _ (by omega)

/-- A contracting group stores at most two coefficient bits per source
coefficient, even before counting the omitted residual positions. -/
theorem Request.storage (q : Request U R r p)
    (h : q.recursiveVolume ≤ 2^Fintype.card U * Fintype.card R) :
    Fintype.card q.inputs.carrier ≤ 2 * Fintype.card (Σ _ : Active U r, R) := by
  cases q with
  | leaf =>
    change Fintype.card (Σ _ : Active U r, R) ≤ _
    omega
  | more s =>
    let T := s.shared.carrier
    have ht : Fintype.card T ≤ Fintype.card R := by
      change Fintype.card ((Finset U × T) ⊕ Residual s.assign) ≤ _ at h
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_finset] at h
      exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) (by positivity)
    change Fintype.card (ChildCoeffs s.assign T r) ≤ _
    rw [Fintype.card_congr (childLayout s.assign r)]
    unfold Output
    rw [Fintype.card_sigma,Fintype.card_sigma,mul_sum]
    apply sum_le_sum
    intro S _
    unfold Children
    rw [Fintype.card_sum]
    have he := Fintype.card_le_of_injective
      (fun i : {i : R // s.assign i ∉ S.val} => i.val) Subtype.val_injective
    omega

variable [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem rowNonempty (i : Degree P k) : Nonempty (DegreeRow P k i) := by
  have hi := i.isLt
  obtain ⟨s,h⟩ := powersetCard_nonempty.mpr
    (show i.val ≤ (univ : Finset P).card by rw [card_univ]; omega)
  exact ⟨⟨s,(mem_powersetCard.mp h).2⟩⟩

abbrev NextInputs (Q : Groups P U k m L D) := Σ i, (Q i).request.inputs.carrier
abbrev PrepWork (Q : Groups P U k m L D) := Σ i, (Q i).request.temp.carrier

def prepMap (Q : Groups P U k m L D) :
    Bits (Active (P ⊕ U) k) →ₗ[Bit] Bits (NextInputs Q) :=
  childData (P := P) (U := U) (X := fun i => (Q i).request.inputs.carrier)
    k (fun i => (Q i).request.prepare)

def nextMap (Q : Groups P U k m L D) :
    Bits (NextInputs Q) →ₗ[Bit] Bits (Σ i, (Q i).request.bank.carrier) :=
  CleanAddition.blockMap (fun i => (Q i).request.evaluate)

theorem prepCorrect (Q : Groups P U k m L D) :
    (nextMap Q).comp (prepMap Q) = groupInputs Q := by
  apply LinearMap.ext
  intro x
  funext t
  exact congrFun (DFunLike.congr_fun (Q t.1).request.factor
    (fun z => x ((inputOrder k).symm ⟨t.1,z⟩))) t.2

theorem prepStorage (Q : Groups P U k m L D) (hd : 0 ≤ D) :
    Fintype.card (NextInputs Q) ≤ 2 * Fintype.card (Active (P ⊕ U) k) := by
  unfold NextInputs
  rw [Fintype.card_congr (inputOrder k),Fintype.card_sigma,Fintype.card_sigma,mul_sum]
  apply sum_le_sum
  intro i _
  apply Request.storage
  have h := (Q i).live.trans (mul_le_of_le_one_left (by positivity)
    (sub_le_self _ (by positivity)))
  exact_mod_cast h

def prepRows {n d : ℕ} (prefixOrder : Fin n ≃ P) (vars : Fin d ≃ U)
    (Q : Groups P U k m L D) :
    List (List (CNOT (AdditionWires (Active (P ⊕ U) k) (NextInputs Q) (PrepWork Q)))) :=
  let rows := fun i => (Q i).request.preLayers (rowOrders prefixOrder vars i)
  let raw := (List.range (12*(10*L+1)+12)).map fun j =>
    (List.finRange (min (Fintype.card P) k+1)).flatMap fun i =>
      (if h : j < (rows i).length then (rows i)[j] else []).map
        (CNOT.embed (TableProgram.slot i))
  let layout := CleanAddition.tableLayout (X := fun i => RowInput P U k i)
    (Y := fun i => (Q i).request.inputs.carrier) (V := fun i => (Q i).request.temp.carrier)
  let e := (inputOrder (P := P) (U := U) k).symm.sumCongr
    ((Equiv.refl (NextInputs Q)).sumCongr (Equiv.refl (PrepWork Q)))
  CNOT.embedLayers e.toEmbedding (CNOT.embedLayers layout.toEmbedding raw)

theorem prepCircuit {n d : ℕ} (prefixOrder : Fin n ≃ P) (vars : Fin d ≃ U)
    (Q : Groups P U k m L D) :
    let n := Fintype.card (Active (P ⊕ U) k)
    let p := 10*L+1
    ∃ A : CleanAddition (prepMap Q) (PrepWork Q),
      A.layers.length = 12*p+12 ∧
      A.layers.flatten.length ≤ n * coefficientFactor p ∧
      Fintype.card (PrepWork Q) ≤ n * coefficientFactor p ∧
      A.layers = prepRows prefixOrder vars Q := by
  intro n p
  have h (i : Degree P k) := @Request.generate U (DegreeRow P k i) _ _ _ _
    (k-i.val) p (rowNonempty i) (rowOrders prefixOrder vars i) (Q i).request
  choose A hd hg hw heq using h
  obtain ⟨B,hB,db,gb⟩ := CleanAddition.orderedTables _ (List.nodup_finRange _)
    (fun i => List.mem_finRange i) A (12*p+12) hd
  let g := Equiv.refl (Σ i, (Q i).request.inputs.carrier)
  obtain ⟨gc,dc⟩ := B.reindex_resources (inputOrder k).symm g
  have he : n * coefficientFactor p =
      ∑ i : Degree P k, Fintype.card (RowInput P U k i) * coefficientFactor p := by
    unfold n
    rw [Fintype.card_congr (inputOrder k),Fintype.card_sigma,sum_mul]
  refine ⟨B.reindex (inputOrder k).symm g,dc.trans db,?_,?_,?_⟩
  · rw [gc,gb,he]
    exact sum_le_sum (fun i _ => hg i)
  · unfold PrepWork
    rw [Fintype.card_sigma,he]
    exact sum_le_sum (fun i _ => hw i)
  · simp only [CleanAddition.reindex,hB,TableProgram.place,TableProgram.inOrder,
      TableProgram.merge,TableProgram.layerAt,TableProgram.stage,heq,prepRows]
    rfl

end
end QLDPCEncoding.AdditiveFFT
