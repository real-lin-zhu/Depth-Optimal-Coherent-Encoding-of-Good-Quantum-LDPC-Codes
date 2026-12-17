import QLDPCEncoding.BatchJobs
import QLDPCEncoding.EvalTree
import QLDPCEncoding.NodeSchedule

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    {m L r n : ℕ} {D : ℝ} {t : Task}

/-- A direct group needs no interpolation. A continuing group uses
the matrix retained with its verified coefficient circuit. -/
def Request.jobs : Request U R r (10*L+1) → List SectionJob
  | .leaf => []
  | .more s => Suffix.jobs s.source.ord.vars r s.source.ord.rows
      s.assign s.source.matrix

def JobBound (L b : ℕ) (xs : List SectionJob) : Prop :=
  xs.length ≤ b ∧ ∀ j ∈ xs, j.Fits L

theorem Request.jobs_bound (z : Request U R r (10*L+1)) :
    JobBound L (2^Fintype.card U) z.jobs := by
  cases z with
  | leaf => simp [JobBound,jobs]
  | more s =>
    obtain ⟨hl,hf,_⟩ := Suffix.jobs_spec s.source.ord.vars r
      s.source.ord.rows s.assign s.source.matrix s.source.fits
    exact ⟨hl,hf⟩

theorem JobBound.append {a b : ℕ} {xs ys : List SectionJob}
    (h : JobBound L a xs) (k : JobBound L b ys) : JobBound L (a+b) (xs ++ ys) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add h.1 k.1,?_⟩
  intro j hj
  exact (List.mem_append.mp hj).elim (h.2 j) (k.2 j)

variable {K : Type} [Fintype K]

def gather (o : VisitOrder K) (f : K → List SectionJob) := o.items.flatMap f

theorem gather_bound (o : VisitOrder K) {f : K → List SectionJob} {b : K → ℕ}
    (h : ∀ i, JobBound L (b i) (f i)) : JobBound L (∑ i, b i) (gather o f) := by
  have aux (xs : List K) : JobBound L (xs.map b).sum (xs.flatMap f) := by
    induction xs with
    | nil => simp [JobBound]
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons]
      exact (h x).append ih
  classical
  have he : o.items.toFinset = univ := by ext; simp [o.all]
  have hsum := List.sum_toFinset b o.unique
  rw [he] at hsum
  rw [hsum]
  exact aux o.items

def Transition.jobs (s : Transition t m L D) :=
  gather (K := Degree (Fin (10*L)) t.cap)
    ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
    fun i => (s.groups i).request.jobs

theorem Transition.jobs_bound (s : Transition t m L D) :
    JobBound L ((10*L+1)*2^(t.dim-10*L)) s.jobs := by
  obtain ⟨hl,hf⟩ := gather_bound
    (K := Degree (Fin (10*L)) t.cap)
    ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
    fun i => (s.groups i).request.jobs_bound
  refine ⟨hl.trans ?_,hf⟩
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
  simp only [Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_left _ _) _)

namespace EvalTree

def jobs : {t : Task} → {n : ℕ} → EvalTree m L D t n → List SectionJob
  | _,_,.leaf _ => []
  | _,_,.split s cs => s.jobs ++ gather s.visit (fun i => jobs (cs i))

theorem jobs_bound (tree : EvalTree m L D t n) :
    JobBound L (tree.internal (fun z => (10*L+1)*2^(z.dim-10*L))) tree.jobs := by
  induction tree with
  | leaf => simp [internal,jobs,JobBound]
  | split s cs ih =>
    rw [jobs,internal]
    exact s.jobs_bound.append (gather_bound s.visit ih)

end EvalTree
end
end QLDPCEncoding.AdditiveFFT
