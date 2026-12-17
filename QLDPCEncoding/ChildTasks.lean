import QLDPCEncoding.NodeCoefficients

/-! Child tasks with their variable sets, caps and stopping decisions.
The maps between their packed input and output wires are bijections. -/
namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

structure Task where
  vars : Index
  cap : ℕ
  order : Fin (Fintype.card vars.carrier) ≃ vars.carrier

abbrev Task.In (t : Task) := Active t.vars.carrier t.cap
abbrev Task.Out (t : Task) := Finset t.vars.carrier

def Task.value (t : Task) : Bits t.In →ₗ[Bit] Bits t.Out := eval t.vars.carrier t.cap
def Task.dim (t : Task) := Fintype.card t.vars.carrier
def Task.volume (t : Task) := 2 ^ t.dim

theorem Task.outputSize (t : Task) : Fintype.card t.Out = t.volume :=
  Fintype.card_finset

theorem Task.inputSize (t : Task) : Fintype.card t.In ≤ t.volume :=
  (Fintype.card_le_of_injective (fun s : t.In => s.val) Subtype.val_injective).trans_eq
    t.outputSize

variable {U R P : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {r p k m L : ℕ} {D : ℝ}

def Request.labels : Request U R r p → Index
  | .leaf => ⟨R⟩
  | .more s => ⟨s.shared.carrier ⊕ R⟩

def Request.direct : Request U R r p → Bool
  | .leaf => true
  | .more _ => false

def childOrder {T : Type} (ord : RowOrders U R) (a : R → U) (j : T ⊕ R) :
    Fin (Fintype.card (childVars a j)) ≃ childVars a j := by
  cases j with
  | inl t => exact ord.vars
  | inr i => exact cardOrder (withoutIndex ord.vars (a i))

def Request.task (q : Request U R r p) (ord : RowOrders U R) : q.labels.carrier → Task :=
  match q with
  | .leaf => fun _ => ⟨⟨U⟩,r,ord.vars⟩
  | .more s => fun j => ⟨@Index.mk _ (childFinite (T := s.shared.carrier) s.assign j)
      (childDec (T := s.shared.carrier) s.assign j),r,childOrder s.source.ord s.assign j⟩

theorem Request.dim (q : Request U R r p) (ord : RowOrders U R) (j : q.labels.carrier) :
    (q.task ord j).cap = r ∧ (q.task ord j).dim ≤ Fintype.card U ∧
      Fintype.card U ≤ (q.task ord j).dim + 1 := by
  cases q with
  | leaf => exact ⟨rfl,le_rfl,Nat.le_succ _⟩
  | more s =>
    change s.shared.carrier ⊕ R at j
    cases j with
    | inl t => exact ⟨rfl,le_rfl,Nat.le_succ _⟩
    | inr i =>
      have he : (Request.task (.more s) ord (.inr i)).dim + 1 = Fintype.card U := by
        change Fintype.card (ExceptVar (s.assign i)) + 1 = _
        rw [Fintype.card_subtype_compl (fun j => j = s.assign i)]
        simp
        have := Fintype.card_pos_iff.mpr (show Nonempty U from ⟨s.assign i⟩)
        omega
      exact ⟨rfl,(Nat.le_succ _).trans_eq he,he.ge⟩

def Request.entry (q : Request U R r p) (ord : RowOrders U R) :
    (Σ j, (q.task ord j).In) ≃ q.inputs.carrier :=
  match q with
  | .leaf => ⟨fun t => ⟨t.2,t.1⟩,fun t => ⟨t.2,t.1⟩,fun _ => rfl,fun _ => rfl⟩
  | .more s => subInputs s.assign r

def Request.exit (q : Request U R r p) (ord : RowOrders U R) :
    (Σ j, (q.task ord j).Out) ≃ q.bank.carrier :=
  match q with
  | .leaf => ⟨fun t => (t.1,t.2),fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩
  | .more s => subOutputs s.assign

theorem Request.wiring (q : Request U R r p) (ord : RowOrders U R) :
    ∀ x, q.evaluate x ∘ q.exit ord =
      CleanAddition.blockMap (fun j => (q.task ord j).value) (x ∘ q.entry ord) := by
  cases q with
  | leaf =>
    intro x
    change Bits (Σ _ : Active U r, R) at x
    funext t
    change (Σ _ : R, Finset U) at t
    change (∑ S ∈ t.2.powerset, expandRows r x S t.1) =
      eval U r (fun s => x ⟨s,t.1⟩) t.2
    rw [evalFull]
    apply sum_congr rfl
    intro S _
    unfold fullCoeffs expandRows
    split <;> rfl
  | more s =>
    exact recursiveChildren s.assign r

theorem Request.volumes (q : Request U R r p) (ord : RowOrders U R) :
    (∑ j, if q.direct then (q.task ord j).volume else 0) = q.directVolume ∧
    (∑ j, if q.direct then 0 else (q.task ord j).volume) = q.recursiveVolume := by
  let o := q.exit ord
  have h : ∑ j, (q.task ord j).volume = Fintype.card q.bank.carrier := by
    rw [← Fintype.card_congr o,Fintype.card_sigma]
    exact sum_congr rfl fun j _ => (q.task ord j).outputSize.symm
  cases q with
  | leaf =>
    simp only [direct,if_true,sum_const_zero,h]
    change Fintype.card (R × Finset U) = 2^Fintype.card U * Fintype.card R ∧ 0 = 0
    rw [Fintype.card_prod,Fintype.card_finset,mul_comm]
    exact ⟨rfl,rfl⟩
  | more s =>
    simp only [direct,Bool.false_eq_true,if_false,sum_const_zero,h]
    exact ⟨rfl,rfl⟩

variable [Fintype P] [DecidableEq P] (Q : Groups P U k m L D)

abbrev Label := Σ i, (Q i).request.labels.carrier
def subtask (j : Label Q) := (Q j.1).request.task (Q j.1).order j.2
def stops (j : Label Q) := (Q j.1).request.direct

theorem childShape (j : Label Q) :
    (subtask Q j).cap ≤ k ∧ (subtask Q j).dim ≤ Fintype.card U ∧
    Fintype.card U ≤ (subtask Q j).dim + 1 := by
  obtain ⟨h,hd⟩ := (Q j.1).request.dim (Q j.1).order j.2
  exact ⟨h.le.trans (Nat.sub_le _ _),hd⟩

theorem childTotals :
    (∑ j, if stops Q j then (subtask Q j).volume else 0) = terminal Q ∧
    (∑ j, if stops Q j then 0 else (subtask Q j).volume) = continuing Q := by
  unfold Label
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  exact ⟨sum_congr rfl fun i _ => ((Q i).request.volumes (Q i).order).1,
    sum_congr rfl fun i _ => ((Q i).request.volumes (Q i).order).2⟩

def childEntry : (Σ j, (subtask Q j).In) ≃ NextInputs Q :=
  let i := fun d => (Q d).request.entry (Q d).order
  ⟨fun t => ⟨t.1.1,i t.1.1 ⟨t.1.2,t.2⟩⟩,
      fun t => ⟨⟨t.1,((i t.1).symm t.2).1⟩,((i t.1).symm t.2).2⟩,
      by
        rintro ⟨⟨d,j⟩,s⟩
        exact congrArg (fun t : Σ z, ((Q d).request.task (Q d).order z).In =>
          (⟨⟨d,t.1⟩,t.2⟩ : Σ z, (subtask Q z).In)) ((i d).symm_apply_apply ⟨j,s⟩),
      by rintro ⟨d,s⟩; simp⟩

def childExit : (Σ j, (subtask Q j).Out) ≃ (Σ i, (Q i).request.bank.carrier) :=
  let o := fun d => (Q d).request.exit (Q d).order
  ⟨fun t => ⟨t.1.1,o t.1.1 ⟨t.1.2,t.2⟩⟩,
      fun t => ⟨⟨t.1,((o t.1).symm t.2).1⟩,((o t.1).symm t.2).2⟩,
      by
        rintro ⟨⟨d,j⟩,s⟩
        exact congrArg (fun t : Σ z, ((Q d).request.task (Q d).order z).Out =>
          (⟨⟨d,t.1⟩,t.2⟩ : Σ z, (subtask Q z).Out)) ((o d).symm_apply_apply ⟨j,s⟩),
      by rintro ⟨d,s⟩; simp⟩

theorem childWiring :
    ∀ x, nextMap Q x ∘ childExit Q =
      CleanAddition.blockMap (fun j => (subtask Q j).value) (x ∘ childEntry Q) := by
  intro x
  funext t
  exact congrFun ((Q t.1.1).request.wiring (Q t.1.1).order (fun z => x ⟨t.1.1,z⟩)) ⟨t.1.2,t.2⟩

end
end QLDPCEncoding.AdditiveFFT
