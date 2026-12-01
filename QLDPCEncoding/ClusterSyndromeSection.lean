import QLDPCEncoding.SyndromeClustering

/-!
# A section of the measured syndrome aligned with the clusters

Each orbit of low-syndrome clusters under kernel translations gets one
representative. A syndrome lift in that representative makes the decoded
logical class constant throughout each original cluster. This is the
classical section in Golowich and Kaufman's well-spreadness argument.
-/

namespace QLDPCEncoding

noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
variable (P : Bits I →ₗ[Bit] Bits K) (S : Submodule Bit (Bits I))
variable {radius C ε : ℝ} (hP : SmallWeightSoundness P S radius C)
  (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 4 * C * ε ≤ radius)

local notation "Low" => LowSyndromeWords P ε
local notation "Cl" => lowSyndromeClusterSetoid P S hP hC hε hr
local notation "transl" => translateLowSyndromeWord P

private theorem translateLowSyndromeWord_zero (x : Low) : transl (0 : P.ker) x = x :=
  Subtype.ext (add_zero _)

private theorem translateLowSyndromeWord_add (c d : P.ker) (x : Low) : transl d (transl c x) = transl (c + d) x :=
  Subtype.ext (add_assoc _ _ _)

private theorem translateLowSyndromeWord_twice (c : P.ker) (x : Low) : transl c (transl c x) = x := by
  apply Subtype.ext
  change x.val + c.val + c.val = x.val
  rw [add_assoc, binary_add_self, add_zero]

private theorem translateLowSyndromeWord_check (c : P.ker) (x : Low) : P (transl c x).val = P x.val := by
  change P (x.val + c.val) = _
  rw [map_add, LinearMap.mem_ker.mp c.property, add_zero]

private def lowSyndromeOrbitSetoid : Setoid Low where
  r x y := ∃ c : P.ker, (Cl).r x (transl c y)
  iseqv := by
    constructor
    · intro x
      exact ⟨0, (translateLowSyndromeWord_zero P x).symm ▸ (Cl).iseqv.refl x⟩
    · rintro x y ⟨c, h⟩
      have ht := (translateLowSyndromeWord_clusters_iff P S hP hC hε hr c x (transl c y)).mpr h
      rw [translateLowSyndromeWord_twice] at ht
      exact ⟨c, (Cl).iseqv.symm ht⟩
    · rintro x y z ⟨c, hxy⟩ ⟨d, hyz⟩
      have ht := (translateLowSyndromeWord_clusters_iff P S hP hC hε hr c y (transl d z)).mpr hyz
      rw [translateLowSyndromeWord_add] at ht
      exact ⟨d + c, (Cl).iseqv.trans hxy ht⟩

private def syndromeOrbit (x : Low) : Quotient (lowSyndromeOrbitSetoid P S hP hC hε hr) :=
  Quotient.mk _ x

private theorem syndromeOrbit_eq_of_cluster {x y : Low} (hxy : (Cl).r x y) :
    syndromeOrbit P S hP hC hε hr x = syndromeOrbit P S hP hC hε hr y := by
  apply Quotient.sound
  refine ⟨0, ?_⟩
  rwa [translateLowSyndromeWord_zero]

private theorem syndromeOrbit_eq_of_check {x y : Low} (hxy : P x.val = P y.val) :
    syndromeOrbit P S hP hC hε hr x = syndromeOrbit P S hP hC hε hr y := by
  apply Quotient.sound
  let c : P.ker := ⟨x.val + y.val, LinearMap.mem_ker.mpr (by rw [map_add, hxy, binary_add_self])⟩
  have ht : transl c y = x := by
    apply Subtype.ext
    change y.val + (x.val + y.val) = x.val
    rw [add_left_comm, binary_add_self, add_zero]
  exact ⟨c, ht.symm ▸ (Cl).iseqv.refl x⟩

private abbrev RealizedLowSyndrome := Set.range (fun x : Low => P x.val)

private def realizeLowSyndrome (x : Low) : RealizedLowSyndrome (P := P) (ε := ε) := ⟨P x.val, ⟨x, rfl⟩⟩

/-- There is a single syndrome readout choice whose correction sends each
cluster into a well-defined logical coset of the stabilizer row space. -/
theorem exists_clusterAlignedSyndromeSection :
    ∃ lift : RealizedLowSyndrome (P := P) (ε := ε) → Low,
      (∀ s, P (lift s).val = s.val) ∧
      ∀ x y : Low, (Cl).r x y →
        (x.val + (lift (realizeLowSyndrome P x)).val) +
          (y.val + (lift (realizeLowSyndrome P y)).val) ∈ S := by
  let orbit := syndromeOrbit P S hP hC hε hr
  let rep (o : Quotient (lowSyndromeOrbitSetoid P S hP hC hε hr)) : Low :=
    Classical.choose (Quotient.exists_rep o)
  have hrep (x : Low) : orbit (rep (orbit x)) = orbit x := Classical.choose_spec (Quotient.exists_rep (orbit x))
  let original (s : RealizedLowSyndrome (P := P) (ε := ε)) : Low := Classical.choose s.property
  have hOriginal (s : RealizedLowSyndrome (P := P) (ε := ε)) : P (original s).val = s.val := Classical.choose_spec s.property
  have hlift (s : RealizedLowSyndrome (P := P) (ε := ε)) : ∃ w : Low,
      P w.val = s.val ∧ (Cl).r (rep (orbit (original s))) w := by
    obtain ⟨c, hc⟩ := Quotient.exact (hrep (original s))
    exact ⟨transl c (original s), (translateLowSyndromeWord_check P c _).trans (hOriginal s), hc⟩
  choose lift hl using hlift
  refine ⟨lift, fun s => (hl s).1, ?_⟩
  intro x y hxy
  let sx := realizeLowSyndrome P x
  let sy := realizeLowSyndrome P y
  have hxo : orbit (original sx) = orbit x := syndromeOrbit_eq_of_check P S hP hC hε hr (hOriginal sx)
  have hyo : orbit (original sy) = orbit y := syndromeOrbit_eq_of_check P S hP hC hε hr (hOriginal sy)
  have horbit : orbit (original sx) = orbit (original sy) :=
    hxo.trans ((syndromeOrbit_eq_of_cluster P S hP hC hε hr hxy).trans hyo.symm)
  have hsy : (Cl).r (rep (orbit (original sx))) (lift sy) := horbit.symm ▸ (hl sy).2
  have hL := (Cl).iseqv.trans ((Cl).iseqv.symm (hl sx).2) hsy
  let cx : P.ker := ⟨x.val + (lift sx).val, LinearMap.mem_ker.mpr (by rw [map_add, (hl sx).1]; exact binary_add_self _)⟩
  let cy : P.ker := ⟨y.val + (lift sy).val, LinearMap.mem_ker.mpr (by rw [map_add, (hl sy).1]; exact binary_add_self _)⟩
  have hx : transl cx (lift sx) = x := by
    apply Subtype.ext
    change (lift sx).val + (x.val + (lift sx).val) = x.val
    rw [add_left_comm, binary_add_self, add_zero]
  have hy : transl cy (lift sy) = y := by
    apply Subtype.ext
    change (lift sy).val + (y.val + (lift sy).val) = y.val
    rw [add_left_comm, binary_add_self, add_zero]
  have ht := (translateLowSyndromeWord_clusters_iff P S hP hC hε hr cx _ _).mpr hL
  rw [hx] at ht
  have hcross : (Cl).r (transl cx (lift sy)) (transl cy (lift sy)) := by
    rw [hy]
    exact (Cl).iseqv.trans ((Cl).iseqv.symm ht) hxy
  have hf := (translateLowSyndromeWord_clusters_iff P S hP hC hε hr cx _ _).mpr hcross
  rw [translateLowSyndromeWord_twice, translateLowSyndromeWord_add] at hf
  have hm := (translateLowSyndromeWord_fixes_cluster_iff P S hP hC hε hr (cy + cx) (lift sy)).mp hf
  change cy.val + cx.val ∈ S at hm
  rwa [add_comm] at hm

end

end QLDPCEncoding
