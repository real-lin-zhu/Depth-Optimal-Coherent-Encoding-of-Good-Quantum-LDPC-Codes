import QLDPCEncoding.FrontierScan

namespace QLDPCEncoding.AdditiveFFT

structure CompiledFrontier where
  labels : Index
  task : labels.carrier → Task
  order : VisitOrder labels.carrier
  inputs : Type
  outputs : Type
  src : FamilyIn task ≃ inputs
  dst : FamilyOut task ≃ outputs

variable {K : Type} [Fintype K] [DecidableEq K]

def CompiledFrontier.join (o : VisitOrder K) (f : K → CompiledFrontier) : CompiledFrontier where
  labels := ⟨Σ i, (f i).labels.carrier⟩
  task p := (f p.1).task p.2
  order := o.join fun i => (f i).order
  inputs := Σ i, (f i).inputs
  outputs := Σ i, (f i).outputs
  src := flattenPorts (B := fun i j => ((f i).task j).In) fun i => (f i).src
  dst := flattenPorts (B := fun i j => ((f i).task j).Out) fun i => (f i).dst

def CompiledTree.frontier : {t : Task} → CompiledTree t → CompiledFrontier
  | t, .leaf _ =>
    ⟨⟨Unit⟩,fun _ => t,⟨[()],List.nodup_singleton _,fun _ => List.mem_singleton_self _⟩,
      t.In,t.Out,⟨fun x => x.2,fun x => ⟨(),x⟩,fun _ => rfl,fun _ => rfl⟩,
      ⟨fun x => x.2,fun x => ⟨(),x⟩,fun _ => rfl,fun _ => rfl⟩⟩
  | _, .split s cs => CompiledFrontier.join s.visit fun i => frontier (cs i)

def Frontier.code {X Y : Type} {T : Bits X →ₗ[Bit] Bits Y} (f : Frontier T)
    (o : VisitOrder f.labels.carrier) : CompiledFrontier :=
  ⟨f.labels,f.task,o,X,Y,f.src,f.dst⟩

variable {m L n : ℕ} {D : ℝ} {t : Task}

theorem CompiledTree.Matches.frontier {c : CompiledTree t} {a : EvalTree m L D t n}
    (h : c.Matches a) : c.frontier = a.frontier.code a.frontierOrder := by
  induction h with
  | leaf => rfl
  | @split t n s cs a b v u ys _ ih =>
    change CompiledFrontier.join s.visit (fun i => (ys i).frontier) = _
    rw [funext ih]
    rfl

end QLDPCEncoding.AdditiveFFT
