import QLDPCEncoding.NodeDescriptor

namespace QLDPCEncoding.AdditiveFFT

structure ChildPorts (J X Y : Type) where
  labels : Index
  tasks : labels.carrier → Task
  stopped : labels.carrier → Bool
  index : J ≃ labels.carrier
  entry : (Σ j, (tasks j).In) ≃ X
  exit : (Σ j, (tasks j).Out) ≃ Y

variable {J K : Type} [Fintype K] [DecidableEq K] {X Y Z : K → Type}

def flattenPorts {A : K → Type} {B : ∀ i, A i → Type} (e : ∀ i, (Σ j, B i j) ≃ X i) :
    (Σ j : Σ i, A i, B j.1 j.2) ≃ (Σ i, X i) where
  toFun t := ⟨t.1.1,e t.1.1 ⟨t.1.2,t.2⟩⟩
  invFun t := ⟨⟨t.1,((e t.1).symm t.2).1⟩,((e t.1).symm t.2).2⟩
  left_inv := by
    rintro ⟨⟨d,j⟩,s⟩
    exact congrArg (fun t : Σ z, B d z =>
      (⟨⟨d,t.1⟩,t.2⟩ : Σ z : Σ i, A i, B z.1 z.2)) ((e d).symm_apply_apply ⟨j,s⟩)
  right_inv := by rintro ⟨d,s⟩; simp

def assemblePorts (key : J ≃ (Σ i, Z i)) (c : ∀ i, ChildPorts (Z i) (X i) (Y i)) :
    ChildPorts J (Σ i, X i) (Σ i, Y i) where
  labels := ⟨Σ i, (c i).labels.carrier⟩
  tasks j := (c j.1).tasks j.2
  stopped j := (c j.1).stopped j.2
  index := key.trans (Equiv.sigmaCongrRight fun i => (c i).index)
  entry := flattenPorts (A := fun i => (c i).labels.carrier)
    (B := fun i j => ((c i).tasks j).In) (fun i => (c i).entry)
  exit := flattenPorts (A := fun i => (c i).labels.carrier)
    (B := fun i j => ((c i).tasks j).Out) (fun i => (c i).exit)

variable {m p u v r k L : ℕ} {D : ℝ}

def castLanes {a b : ℕ} (ha : u = a) (hb : v = b) :
    Lane m u v r ≃ Lane m a b r :=
  (finCongr (by rw [ha,hb])).sumCongr (finCongr hb)

theorem castLanes_code {a b : ℕ} (ha : u = a) (hb : v = b) (j : Lane m u v r) :
    laneCode (castLanes ha hb j) = laneCode j := by
  subst a b
  cases j <;> rfl

abbrev ClassKey (m : ℕ) (P U : Type) [Fintype P] [Fintype U] (k : ℕ) (i : Degree P k) :=
  Lane m (Fintype.card U) (Fintype.card (DegreeRow P k i)) (k-i.val)

def keyLayout (m p u k : ℕ) :
    NodeKey m p u k ≃ Σ i, ClassKey m (Fin p) (Fin u) k i :=
  Equiv.sigmaCongr (degreeCast p k) fun i =>
    castLanes (Fintype.card_fin _).symm (degreeCount i).symm

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]

def Request.ports (q : Request U R r p) (ord : RowOrders U R) (h : q.planned m) :
    ChildPorts (Lane m (Fintype.card U) (Fintype.card R) r)
      q.inputs.carrier q.bank.carrier :=
  ⟨q.labels,q.task ord,fun _ => q.direct,q.laneOrder h rfl rfl ord.rows,
    q.entry ord,q.exit ord⟩

def ClassPlan.ports (c : ClassPlan U R m L r D) :
    ChildPorts (Lane m (Fintype.card U) (Fintype.card R) r)
      c.request.inputs.carrier c.request.bank.carrier :=
  c.request.ports c.order c.planned

def groupPorts (Q : Groups (Fin p) (Fin u) k m L D) :=
  assemblePorts (keyLayout m p u k) fun i => (Q i).ports

theorem groupPorts_code (Q : Groups (Fin p) (Fin u) k m L D) (j : NodeKey m p u k) :
    let c := groupPorts Q
    taskCode (c.tasks (c.index j)) (c.stopped (c.index j)) = nodeCode j := by
  obtain ⟨d,j⟩ := j
  let c := Q (degreeCast p k d)
  let lane := castLanes (Fintype.card_fin u).symm (degreeCount d).symm j
  exact (c.request.lanes c.planned rfl rfl c.order.rows c.order lane).trans
    (castLanes_code _ _ j)

end QLDPCEncoding.AdditiveFFT
