import QLDPCEncoding.NativeSoundnessScales
import QLDPCEncoding.NativeThermal
import QLDPCEncoding.PauliDynamicsBounds
import QLDPCEncoding.PauliMixingTime

/-!
# Passive storage on a native code block
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs QEC.Coding.PauliSymplectic QEC.Coding.StabilizerCode QEC.Semantics Tanner
open scoped ENNReal NNReal

noncomputable section

variable {A C E F G : Type} [Group G] [Nonempty A]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "ZChecks" => nativeZChecks L R H J KA
local notation "XChecks" => nativeXChecks L R H J KB
local notation "ZLabels" => Bool × Face E C G
local notation "XLabels" => Bool × Face C F G
local notation "Faces" => Face A A G
local notation "orth" => nativeChecks_orthogonal L R H J KA KB
local notation "SX" => LinearCode.carrier (parityCheckRowCode XChecks)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode ZChecks)
local notation "Ω" => CSSPauliCoset (I := Faces) SX SZ
local notation "Jump" => Faces × NonidentityPauli
local notation "Reg" => Qubit.QubitRegister Faces
local notation "Ground" => projector ZChecks XChecks orth 0

def pauliStorageWindowLength (c : ℝ) (n : ℕ) : ℝ≥0 := ⟨Real.exp (c * n) / 8, by positivity⟩

/-- The same physical native block, Gibbs state, and correction radius
give storage and a mixing-time lower bound for any reversible rates. -/
def HasNativePauliStorageWindow (Γ : ℝ≥0) (hΓ : 0 < Γ) (a β c : ℝ) : Prop :=
  ∃ (hZ : Function.Surjective ZChecks) (hX : Function.Surjective XChecks),
    let n := Fintype.card Faces
    let r := ⌊a * (n : ℝ)⌋₊
    let gap : ZLabels ⊕ XLabels → ℝ := checkSectorGap n
    let T := pauliStorageWindowLength c n
    0 < r ∧ r ≤ n ∧ ∀ (rate : Ω → Jump → ℝ≥0) (hRate : ∀ e j, rate e j ≤ Γ),
      PauliDetailedBalance ZChecks XChecks rate (cssCosetEnergy ZChecks XChecks orth gap) β →
      (∀ t ≤ T,
        let recover := pauliRecoveredProcess ZChecks XChecks orth rate Γ hΓ hRate r t
        recoveryFailureBound ZChecks XChecks orth recover (1 / 8) ∧
          halfDiamondDistanceOn Ground recover.toLinearMap LinearMap.id ≤ 1 / 8 ∧
          ∀ (ψ : Reg), Ground ψ = ψ → ∀ hn : inner ℂ ψ ψ = 1,
            (3 : ℝ) / 8 ≤ physicalTraceDistance
              (pauliPhysicalEnsemble ZChecks XChecks rate Γ hΓ hRate ψ hn t)
              (nativeGibbs ZChecks XChecks orth hZ hX gap β)) ∧
      (T : ℝ≥0∞) ≤ pauliEncodedMixingTime ZChecks XChecks orth hZ hX rate Γ hΓ hRate gap β

private theorem half_le_checkGap {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℝ) / 2 ≤ (n : ℝ) / (2 * (m : ℝ)) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  apply (le_div_iff₀ (by positivity)).mpr
  have he : (m : ℝ) ≤ n := by exact_mod_cast hmn
  linarith only [he]

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 1400000 in
theorem nativePauliStorageWindow_of_confinement (N : NativeNormalization L R H J)
    (hRows : 0 < Fintype.card C) (hFree : 2 * Fintype.card C < Fintype.card A)
    {d : ℕ} (hd : SemanticStabilizerDistance (binaryCSSSourceValidStabilizerOfParityChecks ZChecks XChecks orth) d)
    (α K : ℝ) (hK : 0 < K)
    (hx : SmallWeightSoundness ZChecks SX (α * Fintype.card Faces) K)
    (hz : SmallWeightSoundness XChecks SZ (α * Fintype.card Faces) K)
    (Γ : ℝ≥0) (hΓ : 0 < Γ) (a β c : ℝ) (hβ : 0 ≤ β)
    (hr₀ : 0 < ⌊a * (Fintype.card Faces : ℝ)⌋₊) (hrn : ⌊a * (Fintype.card Faces : ℝ)⌋₊ ≤ Fintype.card Faces)
    (hsmall : (⌊a * (Fintype.card Faces : ℝ)⌋₊ : ℝ) ≤ α * Fintype.card Faces)
    (hcorrect : 2 * (⌊a * (Fintype.card Faces : ℝ)⌋₊ - 1) < d)
    (hExp : pauliExitCoefficient (Fintype.card Faces) ⌊a * (Fintype.card Faces : ℝ)⌋₊ Γ β (1 / 2 / K) ≤
       Real.exp (-c * Fintype.card Faces)) :
    HasNativePauliStorageWindow L R H J KA KB Γ hΓ a β c := by
  let hZ := N.nativeZChecks_surjective KA
  let hX := N.nativeXChecks_surjective KB
  let n := Fintype.card Faces
  let r := ⌊a * (n : ℝ)⌋₊
  let gap : ZLabels ⊕ XLabels → ℝ := checkSectorGap n
  let T := pauliStorageWindowLength c n
  have hFree' : 0 < Fintype.card A - Fintype.card C := Nat.sub_pos_of_lt (by omega)
  have hpZ : 0 < Fintype.card ZLabels := by rw [N.nativeZChecks_card KA]; positivity
  have hpX : 0 < Fintype.card XLabels := by rw [N.nativeXChecks_card KB]; positivity
  obtain ⟨hZn, hXn⟩ := native_sector_card_le_faces H J KA KB (G := G) hFree.le
  have hg : ∀ b, (1 : ℝ) / 2 ≤ gap b := fun b => Sum.rec
    (fun _ => half_le_checkGap hpZ hZn) (fun _ => half_le_checkGap hpX hXn) b
  have hk : 2 ≤ multiplicity ZChecks XChecks := by
    rw [N.nativeSector_multiplicity KA KB, N.card_free]
    have hpos := Nat.sub_pos_of_lt hFree
    have hp : 1 ≤ (Fintype.card A - 2 * Fintype.card C) * (Fintype.card A - 2 * Fintype.card C) * Fintype.card G :=
      Nat.mul_pos (Nat.mul_pos hpos hpos) Fintype.card_pos
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hp : 2 ^ 1 ≤ _)
  refine ⟨hZ, hX, hr₀, hrn, fun rate hRate hBal => ?_⟩
  have hWin (t : ℝ≥0) (ht : t ≤ T) := cssPauli_exponential_window ZChecks XChecks orth hZ hX hd hr₀
    hcorrect hk gap (1 / 2) K (α * n) (by norm_num) hg hK hsmall hx hz rate Γ hΓ hRate β hβ hBal c hExp t ht
  exact ⟨hWin, pauliEncodedMixingTime_ge ZChecks XChecks orth hZ hX rate Γ hΓ hRate gap β T
    (fun t ht => (hWin t ht).2.2)⟩

end

end QLDPCEncoding
