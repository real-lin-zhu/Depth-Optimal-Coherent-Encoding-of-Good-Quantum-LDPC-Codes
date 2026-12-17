import QLDPCEncoding.IntervalStack

namespace QLDPCEncoding.AdditiveFFT
noncomputable section

/-- Wire bijections from a flat family of ordinary evaluation tasks
to a recursively nested boundary. -/
structure Frontier {X Y : Type} (T : Bits X →ₗ[Bit] Bits Y) where
  labels : Index
  task : labels.carrier → Task
  src : FamilyIn task ≃ X
  dst : FamilyOut task ≃ Y
  correct : ∀ x, T x ∘ dst = familyValue task (x ∘ src)

namespace Frontier
variable {K : Type} {X Y : K → Type} {T : ∀ i, Bits (X i) →ₗ[Bit] Bits (Y i)}

def join [Fintype K] [DecidableEq K] (f : ∀ i, Frontier (T i)) :
    Frontier (CleanAddition.blockMap T) where
  labels := ⟨Σ i, (f i).labels.carrier⟩
  task p := (f p.1).task p.2
  src := flattenPorts (B := fun i j => ((f i).task j).In) fun i => (f i).src
  dst := flattenPorts (B := fun i j => ((f i).task j).Out) fun i => (f i).dst
  correct x := by
    funext y
    obtain ⟨⟨i,j⟩,z⟩ := y
    exact congrFun ((f i).correct (fun a => x ⟨i,a⟩)) ⟨j,z⟩

def unit (t : Task) : Frontier t.value where
  labels := ⟨Unit⟩
  task _ := t
  src := ⟨fun x => x.2,fun x => ⟨(),x⟩,fun _ => rfl,fun _ => rfl⟩
  dst := ⟨fun x => x.2,fun x => ⟨(),x⟩,fun _ => rfl,fun _ => rfl⟩
  correct _ := rfl

theorem width {A B : Type} [Fintype B] {U : Bits A →ₗ[Bit] Bits B} (f : Frontier U) :
    ∑ i, (f.task i).volume = Fintype.card B := by
  rw [← Fintype.card_congr f.dst]
  simp only [Fintype.card_sigma,Task.outputSize]


end Frontier

namespace EvalTree
variable {m L n : ℕ} {D : ℝ} {t : Task}
def frontier {t : Task} {n : ℕ} (a : EvalTree m L D t n) : Frontier a.boundary.solve :=
  match a with
  | .leaf t => Frontier.unit t
  | .split s cs => Frontier.join fun i => frontier (cs i)

theorem frontierShape (a : EvalTree m L D t n) (i : a.frontier.labels.carrier) :
    (a.frontier.task i).cap ≤ t.cap ∧ (a.frontier.task i).dim ≤ t.dim ∧
      t.dim ≤ (a.frontier.task i).dim + n*(10*L+1) := by
  induction a with
  | leaf t => simp [frontier,Frontier.unit]
  | @split t n s cs ih =>
    change Σ j, (cs j).frontier.labels.carrier at i
    obtain ⟨j,k⟩ := i
    change ((cs j).frontier.task k).cap ≤ t.cap ∧
      ((cs j).frontier.task k).dim ≤ t.dim ∧
      t.dim ≤ ((cs j).frontier.task k).dim + (n+1)*(10*L+1)
    obtain ⟨h₁,h₂,h₃⟩ := ih j k
    obtain ⟨g₁,g₂,g₃⟩ := s.shape j
    rw [Nat.succ_mul n]
    split at h₃ <;> omega

end EvalTree
end
end QLDPCEncoding.AdditiveFFT
