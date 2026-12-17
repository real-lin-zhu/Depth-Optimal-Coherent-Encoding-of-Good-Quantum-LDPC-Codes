import QLDPCEncoding.PivotCost

namespace QLDPCEncoding
open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics FastLine Filter
noncomputable section

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]
  {L R : PairedLabels A G} {H J : Matrix C A Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local instance freeSiteCount {ι : Type} [Finite ι] (S T : Set ι) : Fintype (FreeSites S T) := Fintype.ofFinite _

def EncodesWithin (gates depth : ℝ) : Prop :=
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card G
    ∃ layers : List (List (CNOT (Face A A G))),
      CNOT.ValidLayers layers ∧
      CNOT.linearRun layers.flatten = (systematicNormalizer P Q).symm.toLinearMap ∧
      Nat.card (FreeSites (systematicXSites P Q) (systematicZSites P Q)) = (Δ - 2 * r) ^ 2 * g ∧
      LinearMap.range ((coherent (CNOT.runPermutation layers.flatten)).toLinearEquiv.toLinearMap.comp
        ((hadamardLayer (systematicXSites P Q)).comp
          (zeroPadCoordinates (systematicXSites P Q) (systematicZSites P Q)))) =
        (binaryCSSStabilizerCodeOfParityChecks (nativeZChecks L R H J KA) (nativeXChecks L R H J KB)
          (nativeChecks_orthogonal L R H J KA KB)).code.carrier ∧
      ((Nat.card (systematicXSites P Q) + layers.flatten.length : ℕ) : ℝ) ≤ gates ∧
      ((1 + layers.length : ℕ) : ℝ) ≤ depth

def encoderConstant (r Δ k : ℕ) :=
  let v := r*(Δ-r)*Δ
  8*Δ*lineConstant r Δ k + (Δ^2+2*Δ*(2*v+2*r+Δ^2)) + (1+2*Δ*(2*v+2)+2*Δ^2)

theorem collectCosts (Δ a b D n u v : ℕ) (ha : a ≤ D*n) (hb : b ≤ D*n) (hu : u ≤ v*n) :
    4*Δ*(a+b)+u ≤ (8*Δ*D+v)*n := by
  exact (Nat.add_le_add (Nat.mul_le_mul_left (4*Δ) (Nat.add_le_add ha hb)) hu).trans_eq (by ring)

/- The exponent holds uniformly for every admissible pair of native pivots.
N counts the data qubits, including the coordinates used for temporary storage. -/
set_option maxHeartbeats 1000000 in
theorem stageEncoder (k : ℕ)
    (hr : 2*Fintype.card C ≤ Fintype.card A)
    (hc : 1+workFactor 80 k+2 ≤ 2*(Fintype.card A-1))
    (hs : Stage C (Fintype.card C*Fintype.card C*Fintype.card A) k G)
    (ε : ℝ)
    (hscale : let N := Fintype.card (Face A A G)
              ∀ m f : ℕ, m ≤ Nat.log 2 N →
              (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 →
              ((encoderConstant (Fintype.card C) (Fintype.card A) k*N*(1+f):ℕ):ℝ) ≤
                N * Real.log N ^ ((1/2:ℝ)+ε)) :
    let N := Fintype.card (Face A A G)
    EncodesWithin P Q KA KB (N * Real.log N ^ ((1/2:ℝ)+ε))
      (4*encoderConstant (Fintype.card C) (Fintype.card A) k * Real.log N) := by
  intro N
  let Δ := Fintype.card A
  let r := Fintype.card C
  let g := Fintype.card G
  let v := r*(Δ-r)*Δ
  let c := encoderConstant r Δ k
  have hd : 0 < Δ := by unfold Δ; omega
  have hn : g ≤ N := by
    unfold N
    simp only [Face,Fintype.card_prod,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hd)
  obtain ⟨m,f,hm,hg,_,hf,hw⟩ := hs
  have hm' := hg.trans (Nat.log_monotone hn)
  obtain ⟨a,ha,wa,ga,da⟩ := pivotCircuit P k f m (hw _ (normalized _) (pivotTerms P))
  obtain ⟨b,hb,wb,gb,db⟩ := pivotCircuit Q k f m (hw _ (normalized _) (pivotTerms Q))
  obtain ⟨ls,hv,hi,hn',he,hg',hd'⟩ := nativeFromFastLines P Q KA KB a b ha hb _ hr hc wa wb
  refine ⟨ls,hv,hi,hn',he,?_,?_⟩
  · apply le_trans _ (hscale m f hm' hf)
    apply Nat.cast_le.mpr
    apply hg'.trans
    rw [mul_assoc _ g] at ga gb
    rw [mul_assoc c N]
    let w := Δ^2+2*Δ*(2*v+2*r+Δ^2)
    apply (collectCosts Δ _ _ _ _ _ w ga gb
      (Nat.mul_le_mul_left w (Nat.le_mul_of_pos_right g (by omega : 0 < 1+f)))).trans
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ hn)
  · have hx := depthScale m N hm' (lt_of_lt_of_le Fintype.card_pos hn)
    have ht : 1+(m:ℝ) ≤ 4*Real.log N := by
      have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    have hu : 1+ls.length ≤ c*(1+m) := by
      let w := 1+2*Δ*(2*v+2)+2*Δ^2
      apply hd'.trans
      apply (collectCosts Δ _ _ _ _ _ w da db (Nat.le_mul_of_pos_right w (by omega : 0 < 1+m))).trans
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    apply (Nat.cast_le.mpr hu).trans
    push_cast
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg c)).trans_eq (by unfold c r Δ; ring)

end
end QLDPCEncoding
