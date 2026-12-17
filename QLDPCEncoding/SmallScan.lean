import QLDPCEncoding.MaskScan
import QLDPCEncoding.TailSolver

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT

def fromMasks {m : ℕ} (xs : List (Finset (Fin m))) (i : Fin m) :=
  let ys := xs.filterMap fun s =>
    if h : i ∉ s then some (⟨s,h⟩ : {s : Finset (Fin m) // i ∉ s}) else none
  (⟨((ys.map fun s => (s,s)).map (position i).gate),1+xs.length*(2*m+8)⟩ : Counted _)

/-- Reuse one mask table for all coordinates. -/
def scanTransform (m : ℕ) := do
  let bs ← bitMasks m
  let xs ← Counted.scan bs (Suffix.maskFromBits m)
  Counted.scan (List.finRange m).reverse (fromMasks xs)

theorem scanTransform_eq (m : ℕ) : (scanTransform m).value = numberedTransform m := by
  simp only [scanTransform,Counted.bind_value,Counted.scan_value,Suffix.maskFromBits,bitMasks_eq]
  rfl

theorem scanTransform_work (m : ℕ) :
    (scanTransform m).work ≤ 2^m*(1+m)^2*20 := by
  let a := Counted.scan (bitMasks m).value (Suffix.maskFromBits m)
  have h := (bitMasks_spec m).2
  have hl : (bitMasks m).value.length = 2^m := by rw [(bitMasks_spec m).1]; simp
  have ha := Counted.scan_work_le (bitMasks m).value (Suffix.maskFromBits m)
    (m*(m+1)+2*m+2) (fun _ _ => le_rfl)
  rw [hl] at ha
  have hb := Counted.scan_work_le (List.finRange m).reverse (fromMasks a.value)
    (1+a.value.length*(2*m+8)) (fun _ _ => le_rfl)
  have he : a.value.length = 2^m := by simp [a,Counted.scan_value,hl]
  rw [he,List.length_reverse,List.length_finRange] at hb
  simp only [scanTransform,Counted.bind_work]
  apply (Nat.add_le_add h (Nat.add_le_add ha hb)).trans
  have hh : 1 ≤ 2^m := Nat.one_le_two_pow
  have hx := Nat.mul_le_mul_left m hh
  ring_nf at hx ⊢
  omega

end QLDPCEncoding.TailEvaluation

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation
variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (order : Fin m ≃ I) (E : Finset (Finset I))

def smallRowsAt (xs : VisitOrder E) :=
  let f := prefixLayers (cardOrder order)
  CNOT.embedLayers (output E) (CNOT.reverseLayers f) ++
    [localCopy (put E) xs.items] ++ CNOT.embedLayers (output E) f

def smallLayersAt (xs : VisitOrder E) :=
  let e := ((Equiv.refl (↥E)).sumCongr (Equiv.sumEmpty (Finset I) Empty).symm).toEmbedding
  CNOT.embedLayers e (smallRowsAt order E xs)

def scanSmall (xs : VisitOrder E) :=
  let a := scanTransform (Fintype.card I)
  let f := CNOT.embedLayers (cardOrder order).finsetCongr.toEmbedding a.value
  let b := CNOT.embedLayers (output E) (CNOT.reverseLayers f) ++
    [localCopy (put E) xs.items] ++ CNOT.embedLayers (output E) f
  let e := ((Equiv.refl (↥E)).sumCongr (Equiv.sumEmpty (Finset I) Empty).symm).toEmbedding
  let z := CNOT.embedLayers e b
  (⟨z,a.work+12*(1+z.length+z.flatten.length)⟩ : Counted _)

omit [DecidableEq I] in
theorem scanSmall_eq (xs : VisitOrder E) : (scanSmall order E xs).value = smallLayersAt order E xs := by
  simp only [scanSmall,scanTransform_eq]
  rfl

theorem scanSmall_work :
    (scanSmall order E (supportOrder order E)).work ≤ 2^m*(1+m)^2*100 := by
  obtain ⟨A,d,g,h⟩ := smallLayers_spec order E
  change A.layers = smallLayersAt order E (supportOrder order E) at h
  rw [h,← scanSmall_eq] at d g
  let z := (scanSmall order E (supportOrder order E)).value
  change (scanTransform (Fintype.card I)).work+12*(1+z.length+z.flatten.length) ≤ _
  unfold z
  rw [d]
  apply (Nat.add_le_add (scanTransform_work _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left g _))).trans
  have hi : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  rw [hi]
  have he : E.card ≤ 2^m := by simpa [hi] using Finset.card_le_univ E
  have hh : 1 ≤ 2^m := Nat.one_le_two_pow
  have hx := Nat.mul_le_mul_left m hh
  ring_nf at hx ⊢
  omega

end QLDPCEncoding.AdditiveFFT
