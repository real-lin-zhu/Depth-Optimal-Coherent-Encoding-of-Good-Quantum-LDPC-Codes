import QLDPCEncoding.WriterCost

namespace QLDPCEncoding
open QEC.Semantics QEC.Semantics.DensityOperator Filter FastLine
open scoped TensorProduct
noncomputable section

def thermalBudget (N : ℕ) (ε : ℝ) := (N:ℝ) * Real.log N ^ ((1/2:ℝ)+ε)

theorem thermalScale (C : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m f : ℕ, m ≤ Nat.log 2 N →
      (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 →
      ((C*N*(1+f):ℕ):ℝ) + thermalBudget N (ε/2) ≤ thermalBudget N ε := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [gateScale C (ε/2) (half_pos he),ht.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (half_pos he)).comp ht).eventually_ge_atTop 2] with N hb hx hy m f hm hf
  have hp : 0 < Real.log N := zero_lt_one.trans_le hx
  change 2 ≤ Real.log N ^ (ε/2) at hy
  have h : thermalBudget N ε = thermalBudget N (ε/2) * Real.log N ^ (ε/2) := by
    unfold thermalBudget
    rw [mul_assoc,← Real.rpow_add hp]
    congr 2
    ring
  rw [h]
  have hh : 0 ≤ thermalBudget N (ε/2) := by unfold thermalBudget; positivity
  have hu : ((C*N*(1+f):ℕ):ℝ) ≤ thermalBudget N (ε/2) := hb m f hm hf
  nlinarith only [hu,mul_le_mul_of_nonneg_left hy hh]

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3200000

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
variable {L R : PairedLabels A G} {H J : Matrix C A Bit}
variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance GibbsFreeFintype : Fintype (SystematicFreeSites P Q) := Fintype.ofFinite _
local notation "Σs" => NativeSyndromeSites E C C F G
local notation "Λ" => SystematicFreeSites P Q
local notation "Flags" => AdditionWires Σs (Face A A G) (NativePauliWriteWorkspace A A C C G)
local notation "FlagRegister" => Qubit.QubitRegister Flags
local notation "Data" => Qubit.QubitRegister (Face A A G)
local notation "Hz" => nativeZChecks L R H J KA
local notation "Hx" => nativeXChecks L R H J KB

attribute [local instance] nativePauliWriteFlagsDecidableEq

def GibbsWithin (gates depth : ℝ) : Prop :=
  ∃ (init : List (List (CNOT (Face A A G)))) (writer : NativePauliWriteCircuit P Q KA KB)
      (erase : List (List (CheckExtractionGate Flags (Face A A G)))),
    CNOT.ValidLayers init ∧
    (∀ layer ∈ erase, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
    nativeScheduledThermalUnitary P Q KA KB init writer erase =
      (TensorProduct.mk ℂ FlagRegister Data (ket Flags 0)).comp
        (nativeSyndromeUnitary P Q KA KB).toLinearEquiv.toLinearMap ∧
    CNOT.ValidLayers [gibbsCopyLayer (ι := Σs ⊕ Λ)] ∧
    ((Fintype.card (Σs ⊕ Λ) + (gibbsCopyLayer (ι := Σs ⊕ Λ)).length +
      Nat.card (systematicXSites P Q) + erase.flatten.length + writer.gateCount +
      init.flatten.length : ℕ) : ℝ) ≤ gates ∧
    ((3 + erase.length + writer.depth + init.length : ℕ) : ℝ) ≤ depth ∧
    Fintype.card Flags + Fintype.card (Σs ⊕ Λ) ≤
      (11+4*Fintype.card A) * Fintype.card (Face A A G) ∧
    ∀ (gap : Σs → ℝ) (β : ℝ),
      let X := (NormedSpace.exp ((-β : ℂ) • LinearMap.toContinuousLinearMap
        (nativeHamiltonian Hz Hx gap))).toLinearMap
      nativeScheduledGibbsOutput P Q KA KB gap β init writer erase =
        ((LinearMap.trace ℂ Data X).re : ℂ)⁻¹ • X

def thermalConstant (r Δ k e f : ℕ) :=
  2*(3+(Δ*Δ+2)*(Δ*Δ*(2*e*r+2*r*f)+1))+4*writerConstant r Δ k e f+4*encoderConstant r Δ k

theorem stageGibbs (k : ℕ)
    (hr : 2*Fintype.card C ≤ Fintype.card A)
    (hc : 1+workFactor 80 k+2 ≤ 2*(Fintype.card A-1))
    (hs : Stage C (Fintype.card C*Fintype.card C*Fintype.card A) k G)
    (ε : ℝ)
    (hscale : let N := Fintype.card (Face A A G)
              let c := writerConstant (Fintype.card C) (Fintype.card A) k (Fintype.card E) (Fintype.card F)
              ∀ m f : ℕ, m ≤ Nat.log 2 N →
              (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 →
              (((Fintype.card A*Fintype.card A+5+c)*N*(1+f):ℕ):ℝ) +
                thermalBudget N (ε/2) ≤ thermalBudget N ε)
    (enc : let N := Fintype.card (Face A A G)
           EncodesWithin P Q KA KB (thermalBudget N (ε/2))
             (4*encoderConstant (Fintype.card C) (Fintype.card A) k * Real.log N)) :
    let N := Fintype.card (Face A A G)
    GibbsWithin P Q KA KB (thermalBudget N ε)
      (thermalConstant (Fintype.card C) (Fintype.card A) k (Fintype.card E) (Fintype.card F) * Real.log N) := by
  intro N
  let Δ := Fintype.card A
  let r := Fintype.card C
  let e := Fintype.card E
  let f := Fintype.card F
  let c := writerConstant r Δ k e f
  let d := 3+(Δ*Δ+2)*(Δ*Δ*(2*e*r+2*r*f)+1)
  obtain ⟨init,hvalid,hi,_,_,hig,hid⟩ := enc
  obtain ⟨w,m,u,hm,hn,hu,hg,hd⟩ := stageWriter P Q KA KB k hr hc hs
  obtain ⟨erase,hv,hspec,hcopy,hg',hd',hw,hout⟩ := scheduledGibbsFromWriter P Q KA KB init w hi
  refine ⟨init,w,erase,hvalid,hv,hspec,hcopy,?_,?_,hw,hout⟩
  · rw [Nat.cast_add]
    apply le_trans _ (hscale m u hn hu)
    apply add_le_add
    · apply Nat.cast_le.mpr
      rw [add_mul,add_mul]
      exact Nat.add_le_add (hg'.trans (Nat.le_mul_of_pos_right _ (by omega))) hg
    · exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hig
  · have hx := depthScale m N hn (by unfold N; exact Fintype.card_pos)
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hw₁ : (w.depth:ℝ) ≤ 4*c*Real.log N := by
      apply (Nat.cast_le.mpr hd).trans
      push_cast
      exact (mul_le_mul_of_nonneg_left (by linarith only [hx,h₁] : 1+(m:ℝ) ≤ 4*Real.log N)
        (Nat.cast_nonneg c)).trans_eq (by unfold c r Δ e f; ring)
    have hw₂ : ((3+erase.length:ℕ):ℝ) ≤ 2*d*Real.log N := by
      apply (Nat.cast_le.mpr hd').trans
      change (d:ℝ) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left (h₁.trans hx) (Nat.cast_nonneg d)]
    have hw₃ : (init.length:ℝ) ≤ 4*encoderConstant r Δ k*Real.log N :=
      (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hid
    rw [Nat.cast_add,Nat.cast_add]
    apply (add_le_add (add_le_add hw₂ hw₁) hw₃).trans_eq
    change _ = ((2*d+4*c+4*encoderConstant r Δ k:ℕ):ℝ)*Real.log N
    push_cast
    ring

end
end QLDPCEncoding
