import QLDPCEncoding.SyndromeEndpointCircuit

/-!
# Uniform size and depth of the endpoint additions

For fixed local degree and rank, the counts are linear in the dyadic
period, with one copy of each addressed gate per group element.
-/

namespace QLDPCEncoding

noncomputable section

private theorem affine_le_mul_succ (a b t : ℕ) : a * t + b ≤ (a + b) * (t + 1) := by
  calc
    _ ≤ (a * t + b * t) + (a + b) := Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    _ = _ := by ring

def endpointGateConstant (Δ r : ℕ) : ℕ :=
  24 * (r ^ 2 * Δ) + 8 * r ^ 2 + 30 * r + 4 * (r * (Δ - r) * Δ) + 2 * Δ ^ 2 + Δ

def endpointDepthConstant (Δ r : ℕ) : ℕ :=
  24 * (r ^ 2 * Δ) + 8 * r ^ 2 + 4 * (r * (Δ - r) * Δ) + 2 * Δ ^ 2 + 31

namespace SystematicNativePivot

variable {A C G : Type} [Group G] [Fintype A] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq C] [DecidableEq G]
variable {L : PairedLabels A G} {H : Matrix C A Bit}
variable (P : SystematicNativePivot L H)

theorem syndromeEndpointGateBound_le (T : ℕ) :
    P.syndromeEndpointGateBound T ≤ endpointGateConstant (Fintype.card A) (Fintype.card C) * (T + 1) * Fintype.card G := by
  let Δ := Fintype.card A
  let r := Fintype.card C
  let g := Fintype.card G
  let c := r ^ 2 * Δ
  let d := r * (Δ - r) * Δ
  have hp : (P.syndromePivotProgram T).gateCount ≤ (4 * T * c + 2 * r ^ 2 + 2 * r) * g :=
    (P.syndromePivotProgram_resources T).1
  have hi : (P.inverseProgram T).gateCount ≤ (4 * T * c + 2 * d + 2 * r) * g := by
    simpa only [c, r, Δ, pow_two] using (P.inverseProgram_resources T).1
  rw [syndromeEndpointGateBound, Fintype.card_prod, Fintype.card_prod]
  calc
    _ ≤ 4 * ((4 * T * c + 2 * r ^ 2 + 2 * r) * g + 4 * (r * g)) + 2 * (r * g) +
        (2 * ((4 * T * c + 2 * d + 2 * r) * g + g * Δ ^ 2) + Δ * g) := by
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp _)) _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)) _)
    _ = ((24 * c) * T + (8 * r ^ 2 + 30 * r + 4 * d + 2 * Δ ^ 2 + Δ)) * g := by ring
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right g (affine_le_mul_succ (24 * c) (8 * r ^ 2 + 30 * r + 4 * d + 2 * Δ ^ 2 + Δ) T)
      simpa only [endpointGateConstant, c, d, Δ, r, g, add_assoc] using h

theorem syndromeEndpointDepthBound_le (T : ℕ) :
    P.syndromeEndpointDepthBound T ≤ endpointDepthConstant (Fintype.card A) (Fintype.card C) * (T + 1) := by
  let Δ := Fintype.card A
  let r := Fintype.card C
  let c := r ^ 2 * Δ
  let d := r * (Δ - r) * Δ
  have hp : (P.syndromePivotProgram T).length ≤ 4 * T * c + 2 * r ^ 2 + 2 := (P.syndromePivotProgram_resources T).2
  have hi : (P.inverseProgram T).length ≤ 4 * T * c + 2 * d + 2 := by
    simpa only [c, r, Δ, pow_two] using (P.inverseProgram_resources T).2
  unfold syndromeEndpointDepthBound
  calc
    _ ≤ 4 * ((4 * T * c + 2 * r ^ 2 + 2) + 4) + 2 + (2 * (4 * T * c + 2 * d + 2 + Δ ^ 2) + 1) := by
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp _)) _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)) _)
    _ = (24 * c) * T + (8 * r ^ 2 + 4 * d + 2 * Δ ^ 2 + 31) := by ring
    _ ≤ _ := by
      have he : endpointDepthConstant Δ r = 24 * c + (8 * r ^ 2 + 4 * d + 2 * Δ ^ 2 + 31) := by
        unfold endpointDepthConstant c d
        ring
      change _ ≤ endpointDepthConstant Δ r * (T + 1)
      rw [he]
      exact affine_le_mul_succ (24 * c) (8 * r ^ 2 + 4 * d + 2 * Δ ^ 2 + 31) T

end SystematicNativePivot

end

end QLDPCEncoding
