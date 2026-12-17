import QLDPCEncoding.NativeThermalPreparation

namespace QLDPCEncoding
open FastLine
noncomputable section

def endpointConstant (r Δ k : ℕ) :=
  12*lineConstant r Δ k + 10*r + 4*(r*(Δ-r)*Δ) + 2*Δ^2 + Δ + 11

def sectorConstant (r Δ k e : ℕ) :=
  2*(2*(r*(Δ*e))+Δ*endpointConstant r Δ k) + 2*(2*(Δ*e)+endpointConstant r Δ k)

def writerConstant (r Δ k e f : ℕ) :=
  2*(sectorConstant r Δ k f+sectorConstant r Δ k e)+2

variable {A C E F G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq C]
  [DecidableEq E] [DecidableEq F] {L R : PairedLabels A G} {H J : Matrix C A Bit}
  (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

theorem sectorCost (k f m e : ℕ) (a : Cost)
    (hg : a.gates ≤ lineConstant (Fintype.card C) (Fintype.card A) k*Fintype.card G*(1+f))
    (hd : a.depth ≤ lineConstant (Fintype.card C) (Fintype.card A) k*(1+m)) :
    let Δ := Fintype.card A
    let r := Fintype.card C
    let g := Fintype.card G
    let c := sectorConstant r Δ k e
    2*(2*(r*(Δ*e*g))+Δ*P.syndromeEndpointGateBound a) ≤ c*g*(1+f) ∧
    2*(2*(Δ*e)+P.syndromeEndpointDepthBound a) ≤ c*(1+m) := by
  intro Δ r g c
  let u := r*(Δ-r)*Δ
  have hv : (translationTerms P.loadBlock).length ≤ u := loadBound P
  have h₁ : P.syndromeEndpointGateBound a ≤ endpointConstant r Δ k*g*(1+f) := by
    unfold SystematicNativePivot.syndromeEndpointGateBound SystematicNativePivot.changeGateBound
    simp only [Fintype.card_prod]
    unfold endpointConstant Δ r g
    unfold u Δ r at hv
    have hx := Nat.mul_le_mul_right (Fintype.card G) hv
    simp only [mul_add,mul_one] at hg ⊢
    linarith only [hg,hx,Nat.zero_le (Fintype.card G),
      Nat.zero_le (Fintype.card C*Fintype.card G*f),
      Nat.zero_le (Fintype.card C*(Fintype.card A-Fintype.card C)*Fintype.card A*Fintype.card G*f),
      Nat.zero_le (Fintype.card A^2*Fintype.card G*f),
      Nat.zero_le (Fintype.card A*Fintype.card G*f),Nat.zero_le (Fintype.card G*f)]
  have h₂ : P.syndromeEndpointDepthBound a ≤ endpointConstant r Δ k*(1+m) := by
    unfold SystematicNativePivot.syndromeEndpointDepthBound SystematicNativePivot.changeDepthBound
    unfold endpointConstant Δ r
    unfold u Δ r at hv
    simp only [mul_add,mul_one] at hd ⊢
    linarith only [hd,hv,Nat.zero_le (Fintype.card C),Nat.zero_le (Fintype.card A),
      Nat.zero_le m,Nat.zero_le (Fintype.card C*m),Nat.zero_le (Fintype.card A*m),
      Nat.zero_le (Fintype.card A^2*m),
      Nat.zero_le (Fintype.card C*(Fintype.card A-Fintype.card C)*Fintype.card A*m)]
  constructor
  · apply (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+f))
      (Nat.mul_le_mul_left Δ h₁))).trans
    unfold c sectorConstant
    rw [add_mul,add_mul]
    exact (le_of_eq (by ring)).trans (Nat.le_add_right _ _)
  · apply (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+m))
      h₂)).trans
    unfold c sectorConstant
    rw [add_mul]
    exact (le_of_eq (by ring)).trans (Nat.le_add_left _ _)

theorem stageWriter (k : ℕ)
    (hr : 2*Fintype.card C ≤ Fintype.card A)
    (hc : 1+workFactor 80 k+2 ≤ 2*(Fintype.card A-1))
    (hs : Stage C (Fintype.card C*Fintype.card C*Fintype.card A) k G) :
    let N := Fintype.card (Face A A G)
    let c := writerConstant (Fintype.card C) (Fintype.card A) k (Fintype.card E) (Fintype.card F)
    ∃ (w : NativePauliWriteCircuit P Q KA KB) (m f : ℕ), 1 ≤ m ∧ m ≤ Nat.log 2 N ∧
      (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 ∧
      w.gateCount ≤ c*N*(1+f) ∧ w.depth ≤ c*(1+m) := by
  intro N c
  let Δ := Fintype.card A
  let r := Fintype.card C
  let g := Fintype.card G
  have hd : 0 < Δ := by unfold Δ; omega
  have hn : g ≤ N := by
    unfold N
    simp only [Face,Fintype.card_prod,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hd)
  obtain ⟨m,f,hm,hg,_,hf,hw⟩ := hs
  obtain ⟨a,ha,wa,ga,da⟩ := pivotCircuit P k f m (hw _ (normalized _) (pivotTerms P))
  obtain ⟨b,hb,wb,gb,db⟩ := pivotCircuit Q k f m (hw _ (normalized _) (pivotTerms Q))
  have fit : (1+workFactor 80 k)*(r*g) ≤ N := by
    calc
      _ ≤ 2*Δ*(r*g) := Nat.mul_le_mul_right _ (by unfold Δ; omega)
      _ = Δ*(2*r*g) := by ring
      _ ≤ Δ*(Δ*g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
      _ = _ := by simp only [N,Face,Fintype.card_prod,Δ,g]
  obtain ⟨w,h₁,h₂⟩ := exists_nativePauliWriteCircuit P Q KA KB ha hb (wa.trans fit) (wb.trans fit)
  obtain ⟨ag,ad⟩ := sectorCost P k f m (Fintype.card F) a ga da
  obtain ⟨bg,bd⟩ := sectorCost Q k f m (Fintype.card E) b gb db
  refine ⟨w,m,f,by omega,hg.trans (Nat.log_monotone hn),hf,?_,?_⟩
  · apply h₁.trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add ag bg))
      (Nat.le_mul_of_pos_right (2*N) (by omega : 0 < 1+f))).trans
    unfold c writerConstant
    rw [add_mul,add_mul]
    apply Nat.add_le_add_right
    rw [← add_mul,← add_mul,← mul_assoc,← mul_assoc]
    gcongr
  · apply h₂.trans
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add ad bd))
      (Nat.le_mul_of_pos_right 2 (by omega : 0 < 1+m))).trans_eq (by unfold c writerConstant; ring)

end
end QLDPCEncoding
