import QLDPCEncoding.WeavePlan
import QLDPCEncoding.ClassCache
import QLDPCEncoding.OffsetSafety
import QLDPCEncoding.ForestBanks
import QLDPCEncoding.OrderedCoordinates

namespace QLDPCEncoding.AdditiveFFT
open EvalTree Finset

def sliceCharge (m : ℕ) := 25*2^m*m^96

def SlicePlan (m k L : ℕ) : Prop :=
    let B := intervalRounds m k
    let P := Fin (3*L)
    let U := Fin (m-3*L)
    let po := cardOrder (Equiv.refl P)
    let vo := cardOrder (Equiv.refl U)
    let t := fun _ : Finset P => (⟨⟨U⟩,k,vo⟩ : Task)
    let o := (WireOrder.masks po).toVisitOrder
    let u := VisitIndex.masks po
    (∃ c, LayerStream.plan m L B k (2^m) L t o u = some c ∧
      c ≤ L*m^39 + passPlan m L B k (2^m) L t o u*m^39) ∧
    DegreeSchedule L ∧
    TaskTape.planOK m L B k (2^m) L t o u ∧
    (slicedIndexed po vo m L B k (2^m)).isSome = true ∧
    offsetsSafe m L B k (2^m) L t o u ∧
    accessPlan m L B k L t o u ∧
    ∃ (s : Settings m L B (2^m) ((m:ℝ)/2-k))
      (h : ∀ i, Ready m L B (2^m) L ((m:ℝ)/2-k) (t i)),
      forestWork s L t h +
        (emitTerminal m (planIntervals m L B k (2^m) L (o.items.map (codeOf t))).terminal).work +
        packingWork s k L o t h + directoryWork m L B k (2^m) L t o u +
        (L*m^39 + L*(2^m*m^70)) ≤ sliceCharge m

/-- The actual mask-indexed roots used by fastAt, with integer parameters.
The bound includes local arithmetic, packing, terminal emission and the
prefix stream. Wire relabeling and physical output have separate costs. -/
theorem sliceCharge_covers {m k L : ℕ} (hm : 1 ≤ m) (hl : 64 ≤ L)
    (hL : L = Nat.clog 2 (m+2)) (hD : 128*Real.sqrt m*L ≤ (m:ℝ)/2-k) :
    SlicePlan m k L := by
  obtain ⟨s,hs,ht,hb⟩ := integerParameters hm hl hL hD
  unfold SlicePlan
  intro B P U po vo t o u
  have hp : 3*L ≤ m := by
    have h : 3 ≤ L^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (L^3) (positiveB s),Nat.mul_le_mul_right L h]
  have hu : Fintype.card U + 3*L = m := by
    rw [Fintype.card_fin]; omega
  have hB : B ≤ m := (Nat.le_mul_of_pos_right B (by positivity : 0 < L^3)).trans hs
  let a : Task := ⟨⟨U⟩,k,vo⟩
  have ha : a.dim + 3*L = m := hu
  have hv : 2^(3*L)*a.volume = 2^m := by rw [Task.volume,← pow_add,add_comm,ha]
  have hvol : volume t = 2^m := by
    change volume (fun _ : Finset P => a) = _
    simpa [volume,P] using hv
  have hr := sliceReady s hs rfl hb a ha rfl hv
  obtain ⟨V,A,_,_,_,he,_⟩ := slicedAdder po vo k s hs ht (Fintype.card_fin _) hu rfl rfl hb
  refine ⟨LayerStream.plan_spec s rfl (by omega) hB L t o u (fun _ => hr),
    degreeSchedule_spec (by omega),(TaskTape.plan_spec s rfl hL L t o u (fun _ => hr)).1,
    ?_,(verifiedOffsets s rfl hB L t o u (fun _ => hr) hvol.le).1,
    accessPlan_spec s rfl (by omega) hL hB L t o u (fun _ => hr) hvol.le
      ((VisitIndex.Access.linear o (rankWidth m)).relabel u) ?_,
    s,fun _ => hr,indexedGeneration o u s hs rfl (by omega) hL t _ hvol⟩
  · rw [slicedIndexed_eq,he]; rfl
  · rw [visitLength,Fintype.card_finset,Fintype.card_fin]
    have hm' : 4 ≤ m := by omega
    have h₁ : 2^(3*L) ≤ m^29 := by
      have := sectionDimension hm' hL
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 3*L ≤ 10*L+1 by omega)
      have := Nat.pow_le_pow_right (n := m) (by omega) (by decide : 22 ≤ 29)
      omega
    have h₂ : L*m^28 ≤ m^29 := (Nat.mul_le_mul_right _ s.hL).trans_eq (pow_succ' m 28).symm
    exact (Nat.add_le_add h₁ h₂).trans (by
      rw [← two_mul,show m^31 = m^2*m^29 from pow_add m 2 29]
      exact Nat.mul_le_mul_right _ (by nlinarith))

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.TailProjection
open AdditiveFFT
variable {I : Type} [Fintype I] [DecidableEq I] {E F : Finset (Finset I)} {k j : ℕ}

/-- Only the low branch at or above the cutoff runs the sliced compiler. -/
def TailPlan.forestCharge (p : TailPlan E k) (m : ℕ) :=
  match p with
  | .low _ _ => if 64 ≤ Nat.clog 2 (m+2) then sliceCharge m else 0
  | .high _ _ => 0

theorem TailPlan.pairCharge (p : TailPlan E k) (m : ℕ) :
    p.forestCharge m + p.other.forestCharge m =
      if 64 ≤ Nat.clog 2 (m+2) then sliceCharge m else 0 := by
  cases p <;> simp [forestCharge,other]

theorem TailPlan.twoCalls (p : TailPlan E k) (q : TailPlan F j) (m : ℕ) :
    p.forestCharge m + p.other.forestCharge m +
    (q.forestCharge m + q.other.forestCharge m) ≤ 2*sliceCharge m := by
  rw [p.pairCharge,q.pairCharge,two_mul]
  split <;> omega

end QLDPCEncoding.TailProjection
