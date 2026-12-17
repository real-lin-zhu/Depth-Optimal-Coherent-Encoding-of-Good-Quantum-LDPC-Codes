import QLDPCEncoding.NumericKernel

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailEvaluation

def maskScan (m : ℕ) : Counted (List (Finset (Fin m))) := do
  let bits ← bitMasks m
  Counted.scan bits (Suffix.maskFromBits m)

theorem maskScan_eq (m : ℕ) : (maskScan m).value = masks m := by
  simp only [maskScan,Counted.bind_value,Counted.scan_value,Suffix.maskFromBits,bitMasks_eq]

def cutoffCost (m : ℕ) := (maskScan m).work+2^m*(4*m+4)

theorem cutoffCost_le (m : ℕ) : cutoffCost m ≤ (1+2^m)*(12*(m+1)^2) := by
  have h := (bitMasks_spec m).2
  have ht := Counted.scan_work_le (bitMasks m).value (Suffix.maskFromBits m)
    (m*(m+1)+2*m+2) (fun _ _ => le_rfl)
  rw [show (bitMasks m).value.length = 2^m by rw [(bitMasks_spec m).1]; simp] at ht
  unfold cutoffCost maskScan
  rw [Counted.bind_work]
  apply (Nat.add_le_add_right (Nat.add_le_add h ht) _).trans
  nlinarith [Nat.zero_le (2^m*m^2),Nat.zero_le (2^m*m),Nat.zero_le (2^m)]

variable {m : ℕ} (P : Finset (Fin m) → Prop) [DecidablePred P]

def selectedScan : List {s // P s} :=
  (maskScan m).value.filterMap fun s => if h : P s then some ⟨s,h⟩ else none

theorem selectedScan_eq : selectedScan P = selectMasks P := by
  rw [selectedScan,maskScan_eq]
  rfl

/-- The charge covers the two cardinality predicates used by the kernel. -/
def cutoff : VisitOrder (Finset.univ.filter P : Finset (Finset (Fin m))) :=
  let f : {s // P s} ≃ (Finset.univ.filter P : Finset (Finset (Fin m))) :=
    (Equiv.refl _).subtypeEquiv (by simp)
  have h : (selectedScan P).Nodup ∧ ∀ s, s ∈ selectedScan P := by
    rw [selectedScan_eq]
    exact selected P
  ⟨(selectedScan P).map f,h.1.map f.injective,
    fun y => List.mem_map.mpr ⟨f.symm y,h.2 _,f.apply_symm_apply y⟩⟩

theorem cutoff_eq : cutoff P = supportOrder (Equiv.refl _) (Finset.univ.filter P) := by
  suffices h : (cutoff P).items = (supportOrder (Equiv.refl _) (Finset.univ.filter P)).items by
    generalize cutoff P = a at *
    generalize supportOrder (Equiv.refl _) (Finset.univ.filter P) = b at *
    cases a
    cases b
    cases h
    rfl
  apply List.map_injective_iff.mpr (Subtype.val_injective)
  simp only [cutoff,supportOrder,selectedScan_eq,selectMasks,List.map_filterMap]
  congr 1
  funext s
  by_cases h : P s <;> simp [h]
  rfl

open TailProjection

theorem dual_filter :
    (Finset.univ.filter (fun s : Finset (Fin m) => P sᶜ)) =
      dual (Finset.univ.filter P) := by
  ext
  simp [dual]

def dualCutoff : VisitOrder (dual (Finset.univ.filter P)) :=
  dual_filter P ▸ cutoff (fun s => P sᶜ)

theorem dualCutoff_eq :
    dualCutoff P = supportOrder (Equiv.refl _) (dual (Finset.univ.filter P)) := by
  unfold dualCutoff
  rw [cutoff_eq]
  exact (show ∀ (D : Finset (Finset (Fin m)))
    (h : (Finset.univ.filter (fun s => P sᶜ)) = D),
    (h ▸ supportOrder (Equiv.refl _) (Finset.univ.filter (fun s => P sᶜ)) : VisitOrder D) =
      supportOrder (Equiv.refl _) D from by rintro _ rfl; rfl) _ _

end QLDPCEncoding.FastLine
