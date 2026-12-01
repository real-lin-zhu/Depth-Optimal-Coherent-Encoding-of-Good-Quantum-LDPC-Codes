import QLDPCEncoding.PauliCosetEnergy

/-!
# Counting Pauli classes in the syndrome sectors
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.CSSGibbs

noncomputable section

variable {I κZ κX : Type} [Fintype I] [DecidableEq I] [Fintype κZ] [Fintype κX]
  (P : Bits I →ₗ[Bit] Bits κZ) (Q : Bits I →ₗ[Bit] Bits κX)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)

local notation "SX" => LinearCode.carrier (parityCheckRowCode (ι := I) Q)
local notation "SZ" => LinearCode.carrier (parityCheckRowCode (ι := I) P)
local notation "Ω" => CSSPauliCoset (I := I) SX SZ
local notation "Syn" => Bits (κZ ⊕ κX)

theorem cssCosetSyndrome_surjective (hP : Function.Surjective P) (hQ : Function.Surjective Q) :
    Function.Surjective (cssCosetSyndrome P Q horth) := by
  intro s
  obtain ⟨x, hx⟩ := hP (fun a => s (.inl a))
  obtain ⟨z, hz⟩ := hQ (fun a => s (.inr a))
  refine ⟨((SX).prod SZ).mkQ (x, z), ?_⟩
  rw [cssCosetSyndrome_mk, hx, hz]
  funext a
  cases a <;> rfl

/-- The quotient has `4^k` classes at each syndrome when the CSS check
maps are surjective. The physical syndrome sector instead has dimension `2^k`. -/
theorem cssCosetSyndrome_fiber_card (hP : Function.Surjective P) (hQ : Function.Surjective Q) (s : Syn) :
    Nat.card {e : Ω // cssCosetSyndrome P Q horth e = s} = (multiplicity P Q) ^ 2 := by
  classical
  let C := cssCosetSyndrome P Q horth
  obtain ⟨z, hz⟩ := cssCosetSyndrome_surjective P Q horth hP hQ s
  let e : {e : Ω // C e = s} ≃ C.ker :=
    { toFun := fun x => ⟨x.val - z, LinearMap.mem_ker.mpr (by rw [map_sub, x.property, hz, sub_self])⟩
      invFun := fun x => ⟨x.val + z, by rw [map_add, LinearMap.mem_ker.mp x.property, hz, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.val z)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val z) }
  let W := (SX).prod SZ
  let Wprod : W ≃ₗ[Bit] SX × SZ :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW : Module.finrank Bit W = checkRank Q + checkRank P := by
    simp only [Wprod.finrank_eq, Module.finrank_prod, checkRank_eq_rowDimension, Dimension_eq_finrank_carrier]
  have hquo : Module.finrank Bit Ω + (checkRank Q + checkRank P) = Fintype.card I + Fintype.card I := by
    have h := W.finrank_quotient_add_finrank
    simp only [hW, Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h
    exact h
  have hC : Module.finrank Bit C.range + Module.finrank Bit C.ker = Module.finrank Bit Ω :=
    C.finrank_range_add_finrank_ker
  have hRange : Module.finrank Bit C.range = checkRank P + checkRank Q := by
    rw [LinearMap.range_eq_top.mpr (cssCosetSyndrome_surjective P Q horth hP hQ), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, checkRank_of_surjective P hP, checkRank_of_surjective Q hQ]
  have hk : Module.finrank Bit C.ker = 2 * (Fintype.card I - checkRank P - checkRank Q) := by
    rw [hRange] at hC
    have hI := checkRanks_le P Q horth
    omega
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Bit), ZMod.card, hk,
    CSSGibbs.multiplicity]
  rw [Nat.mul_comm 2, pow_mul]

end

end QLDPCEncoding
