import QLDPCEncoding.TreeJobs
import QLDPCEncoding.EvaluationListing

namespace QLDPCEncoding.AdditiveFFT
open BinaryKernelElimination

theorem sectionDimension {L m : ℕ} (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) :
    2^(10*L+1)+1 ≤ m^22 := by
  have hpow : 2^L ≤ m^2 := (logFacts hl).2.2.trans (by nlinarith)
  have htop : 2^(10*L+1)+1 ≤ m^22 := by
    rw [pow_succ 2 (10*L),Nat.mul_comm 10 L,pow_mul]
    have hh := Nat.pow_le_pow_left hpow 10
    rw [← pow_mul m] at hh
    change (2^L)^10*2+1 ≤ m^(20+2)
    rw [pow_add]
    have h1 : 1 ≤ m^20 := Nat.one_le_pow _ _ (by omega)
    have h2 : 4 ≤ m^2 := by nlinarith
    change (2^L)^10 ≤ m^20 at hh
    have hmul := Nat.mul_le_mul_left (m^20) h2
    omega
  exact htop

theorem SectionJob.work (j : SectionJob) {L m : ℕ} (hf : j.Fits L)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) : j.compute.work ≤ m^91 := by
  have htop := sectionDimension hm hl
  unfold Fits at hf
  apply (section_work j.matrix j.active).trans
  apply (sectionBudget j.rows j.cols (m^22) (by omega) (by omega)).trans
  rw [← pow_mul]
  change 20*m^88 ≤ m^(3+88)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((show 20 ≤ 4^3 by decide).trans (Nat.pow_le_pow_left hm _))

noncomputable section
variable {T R U W : Type} [Fintype T] [Fintype R] [Fintype U] [Fintype W]
  [DecidableEq T] [DecidableEq R] [DecidableEq U] [DecidableEq W]

/-- The map used by the group really is the one read from the computed
columns. Both the omitted row condition and the size bound hold for
the same computed section. -/
theorem GroupReturn.sections {a : R → U} {r slots work depth size L : ℕ}
    {ord : RowOrders U R} {src : GroupImage R T W}
    (h : GroupReturn ord a T W r slots work depth size src)
    (hp : slots + Fintype.card R ≤ 2^(10*L+1)) :
    let u := ord.rows
    ∃ (v : Fin (Fintype.card T) ≃ T) (C : Bits T →ₗ[Bit] Bits R) (P : Finset U → Bits R →ₗ[Bit] Bits T),
      ∀ S : Finset U, S.card ≤ r →
      let active := fun j => decide (a (u j) ∈ S)
      let job : SectionJob := ⟨_,_,restrictedMatrix u v C active,active⟩
      job.Fits L ∧
      P S = (LinearMap.funLeft Bit Bit v.symm).comp
        ((BinaryKernelElimination.combine job.compute.value).comp (LinearMap.funLeft Bit Bit u)) ∧
      ∀ x i, a i ∈ S → C (P S x) i = x i := by
  intro u
  obtain ⟨M,C,P,_,_,_,_,_,_,_,ht,_,_,_,ho,hp',_⟩ := h
  refine ⟨M.cols,C,P,fun S hs => ?_⟩
  intro active job
  exact ⟨(Nat.add_le_add_right ht _).trans hp,ho S hs,hp' S hs⟩

namespace EvalTree
variable {m L B q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]

/-- Follow the same forest and boundary choices as the charge in visits.
Only continuing groups run elimination, and a final direct leaf has no jobs. -/
def intervalJobs (s : Settings m L B q D) (r : ℕ) {J : Type} [Fintype J] [DecidableEq J]
    (o : VisitOrder J) (t : J → Task) (h : ∀ i, Ready m L B q r D (t i)) : List SectionJob :=
  match r with
  | 0 => []
  | r+1 =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    gather o (fun i => (a i).jobs) ++ intervalJobs s r (nextOrder a o) _ (familyReady a h)

theorem intervalJobs_bound (s : Settings m L B q D) (r : ℕ) (o : VisitOrder K) (t : K → Task)
    (h : ∀ i, Ready m L B q r D (t i)) :
    JobBound L (visits s r t h) (intervalJobs s r o t h) := by
  induction r generalizing K with
  | zero => simp [JobBound,intervalJobs]
  | succ r ih =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    rw [intervalJobs,visits]
    exact (gather_bound o fun i => (a i).jobs_bound).append (ih (nextOrder a o) _ (familyReady a h))

/-- Elimination work for the coefficient jobs of the chosen recursive forest. -/
theorem sectionScan (s : Settings m L B q D) (hb : B*L^3 ≤ m)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (o : VisitOrder K) (t : K → Task) (h : ∀ i, Ready m L B q L D (t i)) (hq : volume t = q)
    : ((intervalJobs s L o t h).map fun j => j.compute.work).sum ≤ 23*q*m^93 := by
  obtain ⟨hn,hf⟩ := intervalJobs_bound s L o t h
  have aux (l : List SectionJob) (ha : ∀ j ∈ l, j.Fits L) :
      (l.map fun j => j.compute.work).sum ≤ l.length*m^91 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (j.work (ha j (by simp)) hm hl)
  exact (aux _ hf).trans ((Nat.mul_le_mul_right _ hn).trans (listingBound s hb t h hq 91))

end EvalTree
end
end QLDPCEncoding.AdditiveFFT
