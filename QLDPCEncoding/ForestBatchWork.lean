import QLDPCEncoding.ClassBill
import QLDPCEncoding.GroupFieldCost
import QLDPCEncoding.BatchScaling
import QLDPCEncoding.MaskScan
import QLDPCEncoding.SectionListing

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    {m L p r n : ℕ} {D : ℝ} {t : Task}

def Split.cached (s : Split U R r p) :=
  Suffix.scanBatch s.source.ord.vars r s.source.ord.rows
    s.source.data.cols s.assign s.source.fits s.source.matrix

theorem Split.cached_layers (s : Split U R r p) :
    let e := (Equiv.refl (Σ _ : Active U r, R)).sumCongr
      ((childLayout (T := s.shared.carrier) s.assign r).symm.sumCongr
        (Equiv.refl (CoeffWork s.assign s.shared.carrier r p)))
    CNOT.embedLayers e.toEmbedding s.cached.value = s.A.layers := by
  rw [s.compiled]
  unfold cached
  rw [Suffix.scanBatch_eq]
  rfl

private theorem pairBound (i : ℕ) : i*(i+1) ≤ 2*2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rcases i with _ | _ | i
    · decide
    · decide
    rw [pow_succ]
    nlinarith

theorem matrixSweep_le {a v p D : ℕ} (hf : a+v ≤ 2^p) (hd : 2^p+1 ≤ D) :
    matrixSweep a (4*v) (2*(p*(p+1))+5) v ≤ 1000*D^4 := by
  have h₁ : 1 ≤ D := by omega
  have h₂ : D ≤ D*D := Nat.le_mul_of_pos_left _ h₁
  have h₃ : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ h₁
  have h₄ : D*D*D ≤ D*D*D*D := Nat.le_mul_of_pos_right _ h₁
  have hp : 2*(p*(p+1))+5 ≤ 9*D := by have hh := pairBound p; omega
  have ha : a ≤ D := by omega
  have hv : v ≤ D := by omega
  calc
    _ ≤ matrixSweep D (4*D) (9*D) D := by unfold matrixSweep; gcongr
    _ ≤ _ := by unfold matrixSweep; nlinarith only [h₁,h₂,h₃,h₄]

def Request.batchWork : Request U R r p → ℕ
  | .leaf => 0
  | .more s => s.cached.work + (groupFieldCost (Fintype.card U) (Fintype.card R) + s.source.data.table.work)

theorem Request.batchWork_le (z : Request U R r (10*L+1)) (hu : Fintype.card U ≤ m)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) :
    z.batchWork ≤ 2^Fintype.card U*(2613*m^88) := by
  cases z with
  | leaf => exact Nat.zero_le _
  | more s =>
    have hdim := sectionDimension hm hl
    have hfit := s.source.fits
    have hfield := groupFieldCost_le hm hu (show Fintype.card R+1 ≤ m^22 by omega)
    have hpow : 1 ≤ (2:ℕ)^Fintype.card U := Nat.one_le_two_pow
    have htab := s.construction.trans (matrixSweep_le hfit hdim)
    rw [← pow_mul,show (22:ℕ)*4 = 88 by decide] at htab
    rw [batchWork]
    refine (Nat.add_le_add (b := 2^Fintype.card U*(1612*m^88)) ?_
      ((Nat.add_le_add hfield htab).trans (Nat.le_mul_of_pos_left _ hpow))).trans ?_
    case refine_2 =>
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      ring_nf
      exact le_rfl
    apply (Suffix.scanBatch_work s.source.ord.vars r s.source.ord.rows
      s.source.data.cols s.assign s.source.fits s.source.matrix).trans
    have hscale := Suffix.mergeBound_le s.source.fits (sectionDimension hm hl)
    rw [← pow_mul,show (22:ℕ)*4 = 88 by decide] at hscale
    have hs : Fintype.card U*(Fintype.card U+1)+4*Fintype.card U+5+1 ≤ 12*m^88 := by
      have he : m^2 ≤ m^88 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith [Nat.mul_le_mul hu (Nat.succ_le_succ hu)]
    apply (Nat.add_le_add_right hpow _).trans
    rw [Nat.add_comm (2^Fintype.card U),← Nat.mul_succ]
    apply Nat.mul_le_mul_left
    omega

def ClassPlan.localWork (z : ClassPlan U R m L r D) :=
  z.request.batchWork + ClassEmission.bill (Fintype.card U) (Fintype.card R)
    z.B.layers.length z.B.layers.flatten.length

theorem ClassPlan.localWork_le (z : ClassPlan U R m L r D) (hu : Fintype.card U ≤ m)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) :
    z.localWork ≤ 2^Fintype.card U*m^94 := by
  have hL : L ≤ m := by
    rw [hl]
    apply Nat.clog_le_of_le_pow
    clear * - hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ i h ih => rw [pow_succ]; omega
  have hv : Fintype.card R + 1 ≤ m^22 := by
    have hp := z.planned
    generalize z.request = q at hp
    cases q with
    | leaf =>
      change Fintype.card R < m^3 at hp
      exact Nat.le_trans hp (Nat.pow_le_pow_right (by omega) (by decide))
    | more s =>
      have := s.source.fits
      have := sectionDimension hm hl
      omega
  apply (Nat.add_le_add (z.request.batchWork_le hu hm hl)
    (ClassEmission.bill_le hm hu hL hv z.depth z.gates)).trans
  rw [← Nat.mul_add,← Nat.add_mul,show 94 = 6+88 from rfl,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    ((show 2613+1000 ≤ 4^6 by decide).trans (Nat.pow_le_pow_left hm _)))

namespace EvalTree

def batchWork : {t : Task} → {n : ℕ} → EvalTree m L D t n → ℕ
  | _,_,.leaf _ => 0
  | _,_,.split s cs => (∑ i, (s.groups i).localWork) + ∑ j, batchWork (cs j)

theorem batchWork_le (tree : EvalTree m L D t n) (ht : t.dim ≤ m) (hm : 4 ≤ m)
    (hl : L = Nat.clog 2 (m+2)) :
    tree.batchWork ≤ tree.internal (localVisits L) * m^94 := by
  induction tree with
  | leaf => simp [batchWork,internal]
  | @split t n s cs ih =>
    rw [batchWork,internal,add_mul,sum_mul]
    refine Nat.add_le_add ?_ (sum_le_sum fun j _ => ih j ((Nat.le_add_right _ _).trans ((s.shape j).2.1.trans ht)))
    apply (sum_le_sum fun i _ => (s.groups i).localWork_le (by rw [Fintype.card_fin]; omega) hm hl).trans
    rw [sum_const,card_univ,smul_eq_mul,localVisits,← mul_assoc]
    simp only [Degree,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_left _ _) _))

variable {B q : ℕ} {K : Type} [Fintype K] [DecidableEq K]

def forestWork (s : Settings m L B q D) (r : ℕ) {J : Type} [Fintype J] [DecidableEq J]
    (t : J → Task) (h : ∀ i, Ready m L B q r D (t i)) : ℕ :=
  match r with
  | 0 => 0
  | r+1 =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    (∑ i, (a i).batchWork) + forestWork s r _ (familyReady a h)

theorem forestWork_le (s : Settings m L B q D) (r : ℕ) (t : K → Task)
    (h : ∀ i, Ready m L B q r D (t i)) (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2)) :
    forestWork s r t h ≤ visits s r t h * m^94 := by
  induction r generalizing K with
  | zero => simp [forestWork]
  | succ r ih =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    rw [forestWork,visits,add_mul,sum_mul]
    exact Nat.add_le_add (sum_le_sum fun i _ => (a i).batchWork_le (h i).1 hm hl) (ih _ (familyReady a h))

/-- The charges of scanBatch, interpolation matrix construction and field arithmetic over every class, including
the traversal and placement of the copy and parity gates. This is a
descriptor and binary arithmetic count with local orders supplied. -/
theorem forestBatchBound (s : Settings m L B q D) (hb : B*L^3 ≤ m)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (t : K → Task) (h : ∀ i, Ready m L B q L D (t i)) (hq : volume t = q) :
    forestWork s L t h ≤ 23*q*m^96 :=
  (forestWork_le s L t h hm hl).trans (listingBound s hb t h hq 94)

end EvalTree
end
end QLDPCEncoding.AdditiveFFT
