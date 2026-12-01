import QLDPCEncoding.CSSReducedWeight
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Boundaries in the phase-free Pauli quotient

Each stabilizer class has a minimum-weight representative. The count
uses its physical support and one of three nonzero Paulis on each site.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.LocallyMinimalDistance QEC.Coding.PauliSymplectic

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev CSSPauliCoset (SX SZ : Submodule Bit (Bits I)) := (Bits I × Bits I) ⧸ (SX.prod SZ)

private theorem pauliCosetWeight_eq_of_sub_mem (S : Submodule Bit (Bits I × Bits I))
    (x y : Bits I × Bits I) (h : x - y ∈ S) :
    cosetWeight pauliPairWeight S.toAddSubgroup x = cosetWeight pauliPairWeight S.toAddSubgroup y := by
  unfold cosetWeight
  congr 1
  ext r
  have forward (a b : Bits I × Bits I) (hab : a - b ∈ S) :
      (∃ c ∈ S, pauliPairWeight (a + c) = r) → ∃ c ∈ S, pauliPairWeight (b + c) = r := by
    rintro ⟨c, hc, hw⟩
    refine ⟨a - b + c, S.add_mem hab hc, ?_⟩
    rwa [show b + (a - b + c) = a + c by abel]
  exact ⟨forward x y h, forward y x (by simpa only [neg_sub] using S.neg_mem h)⟩

/-- Reduced Pauli weight descends to the physical stabilizer quotient. -/
def cssCosetWeight (SX SZ : Submodule Bit (Bits I)) (e : CSSPauliCoset SX SZ) : ℕ :=
  Quotient.lift (cosetWeight pauliPairWeight (SX.prod SZ).toAddSubgroup)
    (fun a b h => pauliCosetWeight_eq_of_sub_mem (SX.prod SZ) a b ((SX.prod SZ).quotientRel_def.mp h)) e

theorem cssCosetWeight_mk (SX SZ : Submodule Bit (Bits I)) (x z : Bits I) :
    cssCosetWeight SX SZ ((SX.prod SZ).mkQ (x, z)) = cssReducedWeight SX SZ (pauliOfComponents x z) := rfl

theorem exists_minimumPauliRepresentative (SX SZ : Submodule Bit (Bits I)) (e : CSSPauliCoset SX SZ) :
    ∃ p : Bits I × Bits I, (SX.prod SZ).mkQ p = e ∧ pauliPairWeight p = cssCosetWeight SX SZ e := by
  obtain ⟨a, rfl⟩ := (SX.prod SZ).mkQ_surjective e
  obtain ⟨b, hb, hw⟩ := exists_minimal_coset_representative pauliPairWeight (SX.prod SZ).toAddSubgroup a
  refine ⟨a + b, ?_, hw⟩
  rw [map_add, show (SX.prod SZ).mkQ b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hb, add_zero]

theorem cssCosetWeight_mk_le (SX SZ : Submodule Bit (Bits I)) (p : Bits I × Bits I) :
    cssCosetWeight SX SZ ((SX.prod SZ).mkQ p) ≤ pauliPairWeight p :=
  Nat.sInf_le ⟨0, (SX.prod SZ).zero_mem, by rw [add_zero]⟩

private theorem pauliPairWeight_add_le (p q : Bits I × Bits I) :
    pauliPairWeight (p + q) ≤ pauliPairWeight p + pauliPairWeight q := by
  have h := weight_binaryMul_le (pauliOfComponents p.1 p.2) (pauliOfComponents q.1 q.2)
  change _ ≤ pauliPairWeight p + pauliPairWeight q at h
  exact h

theorem cssCosetWeight_add_mk_le (SX SZ : Submodule Bit (Bits I)) (e : CSSPauliCoset SX SZ) (p : Bits I × Bits I) :
    cssCosetWeight SX SZ (e + (SX.prod SZ).mkQ p) ≤ cssCosetWeight SX SZ e + pauliPairWeight p := by
  obtain ⟨q, hq, hw⟩ := exists_minimumPauliRepresentative SX SZ e
  rw [← hq, ← map_add]
  calc
    _ ≤ pauliPairWeight q + pauliPairWeight p := (cssCosetWeight_mk_le SX SZ (q + p)).trans (pauliPairWeight_add_le q p)
    _ = _ := by rw [hw, hq]

theorem cssCosetWeight_add_le (SX SZ : Submodule Bit (Bits I)) (e f : CSSPauliCoset SX SZ) :
    cssCosetWeight SX SZ (e + f) ≤ cssCosetWeight SX SZ e + cssCosetWeight SX SZ f := by
  obtain ⟨p, hp, hw⟩ := exists_minimumPauliRepresentative SX SZ f
  rw [← hp]
  calc
    _ ≤ cssCosetWeight SX SZ e + pauliPairWeight p := cssCosetWeight_add_mk_le SX SZ e p
    _ = _ := by rw [hw, hp]

/-- A single-site jump changes the reduced weight by at most one in
either direction, including when the physical Pauli is a stabilizer. -/
theorem cssCosetWeight_singleJump (SX SZ : Submodule Bit (Bits I)) (e : CSSPauliCoset SX SZ) (p : Bits I × Bits I)
    (hp : pauliPairWeight p ≤ 1) :
    cssCosetWeight SX SZ (e + (SX.prod SZ).mkQ p) ≤ cssCosetWeight SX SZ e + 1 ∧
      cssCosetWeight SX SZ e ≤ cssCosetWeight SX SZ (e + (SX.prod SZ).mkQ p) + 1 := by
  have h₁ := cssCosetWeight_add_mk_le SX SZ e p
  have h₂ := cssCosetWeight_add_mk_le SX SZ (e + (SX.prod SZ).mkQ p) p
  rw [add_assoc, ← map_add, binary_add_self, map_zero, add_zero] at h₂
  exact ⟨h₁.trans (Nat.add_le_add_left hp _), h₂.trans (Nat.add_le_add_left hp _)⟩

abbrev NonidentityPauli := {b : Bit × Bit // b ≠ (0, 0)}

theorem card_nonidentityPauli : Fintype.card NonidentityPauli = 3 := by decide

private theorem mem_pauliPairSupport (p : Bits I × Bits I) (i : I) :
    i ∈ support (pauliOfComponents p.1 p.2) ↔ (p.1 i, p.2 i) ≠ (0, 0) := by
  simp [xSupport, zSupport, pauliOfComponents, Prod.ext_iff]
  tauto

/-- The phase-free X, Y or Z at one site, with identity elsewhere. -/
def singleSitePauli (j : I × NonidentityPauli) : Bits I × Bits I :=
  (Pi.single j.1 j.2.val.1, Pi.single j.1 j.2.val.2)

theorem singleSitePauli_weight_le (j : I × NonidentityPauli) : pauliPairWeight (singleSitePauli j) ≤ 1 := by
  let p := singleSitePauli j
  have h : support (pauliOfComponents p.1 p.2) ⊆ {j.1} := by
    intro i hi
    by_contra hn
    have hne : i ≠ j.1 := by simpa using hn
    exact (mem_pauliPairSupport p i).mp hi (by simp [p, singleSitePauli, hne])
  simpa [pauliPairWeight, weight, p] using Finset.card_le_card h

/-- Each phase-free word of weight `r` is encoded by an `r`-site subset
and its nonidentity Pauli labels. -/
theorem pauliSphere_card_le (r : ℕ) :
    Nat.card {p : Bits I × Bits I // pauliPairWeight p = r} ≤ 3 ^ r * (Fintype.card I).choose r := by
  classical
  let sites := (Finset.univ : Finset I).powersetCard r
  let T := {p : Bits I × Bits I // pauliPairWeight p = r}
  let pack : T → (Σ s : sites, s.val → NonidentityPauli) := fun p =>
    let s := support (pauliOfComponents p.val.1 p.val.2)
    ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.property⟩⟩,
      fun i => ⟨(p.val.1 i, p.val.2 i), (mem_pauliPairSupport p.val i).mp i.property⟩⟩
  let read (a : Σ s : sites, s.val → NonidentityPauli) : Bits I × Bits I :=
    let label (i : I) : Bit × Bit := if h : i ∈ a.1.val then (a.2 ⟨i, h⟩).val else 0
    (fun i => (label i).1, fun i => (label i).2)
  have hread (p : T) : read (pack p) = p.val := by
    have hi (i : I) : (if h : i ∈ support (pauliOfComponents p.val.1 p.val.2) then
        (p.val.1 i, p.val.2 i) else (0, 0)) = (p.val.1 i, p.val.2 i) := by
      split
      · rfl
      · rename_i h
        exact (not_ne_iff.mp (fun hh => h ((mem_pauliPairSupport p.val i).mpr hh))).symm
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (hi i)
    · exact congrArg Prod.snd (hi i)
  have hinj : Function.Injective pack := fun p q h => Subtype.ext ((hread p).symm.trans ((congrArg read h).trans (hread q)))
  calc
    _ ≤ Nat.card (Σ s : sites, s.val → NonidentityPauli) := Nat.card_le_card_of_injective pack hinj
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hcard (s : sites) : Fintype.card (s.val → NonidentityPauli) = 3 ^ r := by
        rw [Fintype.card_fun, Fintype.card_coe, card_nonidentityPauli, (Finset.mem_powersetCard.mp s.property).2]
      simp [hcard, sites, Finset.card_powersetCard, Nat.mul_comm]

/-- The boundary has at most `3^r * choose n r` stabilizer classes. -/
theorem cssCosetBoundary_card_le (SX SZ : Submodule Bit (Bits I)) (r : ℕ) :
    Nat.card {e : CSSPauliCoset SX SZ // cssCosetWeight SX SZ e = r} ≤
      3 ^ r * (Fintype.card I).choose r := by
  classical
  let Boundary := {e : CSSPauliCoset SX SZ // cssCosetWeight SX SZ e = r}
  have h (e : Boundary) : ∃ p : {p : Bits I × Bits I // pauliPairWeight p = r}, (SX.prod SZ).mkQ p.val = e.val := by
    obtain ⟨p, hp, hw⟩ := exists_minimumPauliRepresentative SX SZ e.val
    exact ⟨⟨p, hw.trans e.property⟩, hp⟩
  choose p hp using h
  have hinj : Function.Injective p := by
    intro e f h
    apply Subtype.ext
    rw [← hp e, ← hp f, h]
  exact (Nat.card_le_card_of_injective p hinj).trans (pauliSphere_card_le (I := I) r)

end

end QLDPCEncoding
