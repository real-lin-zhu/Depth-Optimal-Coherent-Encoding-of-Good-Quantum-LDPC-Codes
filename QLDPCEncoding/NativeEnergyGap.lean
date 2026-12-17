import QLDPCEncoding.NativeThermalEnergy
import QLDPCEncoding.NativeThermal

namespace QLDPCEncoding
noncomputable section

variable {A C E F G : Type} [Group G]
  [Fintype A] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
  (L R : PairedLabels A G) (H J : Matrix C A Bit)
  (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

/-- Both sectors have independent rows. The common violation energy
in the native Hamiltonian is exactly N/(N-K), as in Section 7. -/
def IndependentNativeChecks : Prop :=
  let n := Fintype.card (Face A A G)
  let k := (Fintype.card A - 2*Fintype.card C)^2 * Fintype.card G
  Function.Surjective (nativeZChecks L R H J KA) ∧
  Function.Surjective (nativeXChecks L R H J KB) ∧
  Fintype.card ((Bool × Face E C G) ⊕ (Bool × Face C F G)) = n-k ∧
  (checkSectorGap n : (Bool × Face E C G) ⊕ (Bool × Face C F G) → ℝ) =
    fun _ => (n:ℝ)/((n:ℝ)-k)

theorem independentNativeChecks (N : NativeNormalization L R H J) :
    IndependentNativeChecks L R H J KA KB := by
  let n := Fintype.card (Face A A G)
  let k := (Fintype.card A - 2*Fintype.card C)^2 * Fintype.card G
  let x := Fintype.card (Bool × Face C F G)
  let z := Fintype.card (Bool × Face E C G)
  have hc : z+x+k = n := by
    have h := N.nativeChecks_card_add_free KA KB
    rw [N.card_free,← pow_two] at h
    exact h
  have he : z = x := by
    unfold z x
    rw [N.nativeZChecks_card KA,N.nativeXChecks_card KB]
    ring
  have hx : 2*(x:ℝ) = (n:ℝ)-k := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 2*x+k = n by omega)
  refine ⟨N.nativeZChecks_surjective KA,N.nativeXChecks_surjective KB,?_,?_⟩
  · rw [Fintype.card_sum]
    change z+x = n-k
    omega
  · funext i
    cases i with
    | inl a =>
      change (n:ℝ)/(2*z) = (n:ℝ)/((n:ℝ)-k)
      rw [he,hx]
    | inr b =>
      change (n:ℝ)/(2*x) = (n:ℝ)/((n:ℝ)-k)
      rw [hx]

end
end QLDPCEncoding
