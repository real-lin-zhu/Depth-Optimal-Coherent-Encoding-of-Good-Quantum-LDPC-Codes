import QLDPCEncoding.CheckExtractionGates
import QLDPCEncoding.ParallelGateLayers

/-!
# Parallel syndrome extraction by check color

Every check keeps the order of its two Hadamards and controlled factors.
Disjoint checks interleave their layers within each color. The colors
run in sequence, and each original flag receives one eigenvalue bit.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
open scoped TensorProduct

noncomputable section

variable {κ F ι : Type} [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
  (flag : κ ↪ F) (xType : κ → Bool) (row : κ → Bits ι)

local notation "Gate" => CheckExtractionGate F ι
local notation "layersFor" => fun a => CheckExtractionGate.checkGateLayers (flag a) (xType a) (row a)
local notation "op" => CheckExtractionGate.operator

def checkBatchLayers : List κ → List (List Gate)
  | [] => []
  | a :: as => mergeGateLayers (layersFor a) (checkBatchLayers as)

private theorem mem_checkBatchLayers (order : List κ) (g : Gate) :
    g ∈ (checkBatchLayers flag xType row order).flatten ↔ ∃ a ∈ order, g ∈ (layersFor a).flatten := by
  induction order with
  | nil => simp [checkBatchLayers]
  | cons a as ih =>
    simp only [checkBatchLayers, mem_mergeGateLayers, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b, hb, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, h⟩

private theorem separate_checkGates {a b : κ} (hab : a ≠ b)
    (hd : Disjoint (hammingSupport (row a)) (hammingSupport (row b))) {g h : Gate}
    (hg : g ∈ (layersFor a).flatten) (hh : h ∈ (layersFor b).flatten) : Disjoint g.wires h.wires := by
  apply Finset.disjoint_left.mpr
  intro wire hw h'w
  have ha := CheckExtractionGate.checkGateLayers_wires _ _ _ g hg hw
  have hb := CheckExtractionGate.checkGateLayers_wires _ _ _ h hh h'w
  cases wire with
  | inl f =>
    have hfa : f = flag a := by simpa [Finset.mem_map] using ha
    have hfb : f = flag b := by simpa [Finset.mem_map] using hb
    exact hab (flag.injective (hfa.symm.trans hfb))
  | inr p =>
    have hpa : p ∈ hammingSupport (row a) := by simpa [Finset.mem_map] using ha
    have hpb : p ∈ hammingSupport (row b) := by simpa [Finset.mem_map] using hb
    exact Finset.disjoint_left.mp hd hpa hpb

private theorem separate_checkBatch {a : κ} {order : List κ} (hn : a ∉ order)
    (hd : ∀ b ∈ order, Disjoint (hammingSupport (row a)) (hammingSupport (row b))) :
    ∀ g ∈ (layersFor a).flatten, ∀ h ∈ (checkBatchLayers flag xType row order).flatten, Disjoint g.wires h.wires := by
  intro g hg h hh
  obtain ⟨b, hb, hh'⟩ := (mem_checkBatchLayers flag xType row order h).mp hh
  have hab : a ≠ b := by
    intro he
    subst b
    exact hn hb
  exact separate_checkGates flag xType row hab (hd b hb) hg hh'

theorem checkBatchLayers_correct (order : List κ) (hn : order.Nodup)
    (hd : ∀ a ∈ order, ∀ b ∈ order, a ≠ b → Disjoint (hammingSupport (row a)) (hammingSupport (row b))) :
    (∀ layer ∈ checkBatchLayers flag xType row order, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      (((checkBatchLayers flag xType row order).flatten).map op).prod =
        (order.map fun a => extractNativeCheck (flag a) (purePauliOperator (xType a) (row a))).prod := by
  induction order with
  | nil => simp [checkBatchLayers]
  | cons a as ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hv, hp⟩ := ih hn fun b hb c hc hbc =>
      hd b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc
    have he : ∀ b ∈ as, Disjoint (hammingSupport (row a)) (hammingSupport (row b)) :=
      fun b hb => hd a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) (fun e => hnot (e ▸ hb))
    have hsep := separate_checkBatch flag xType row hnot he
    constructor
    · exact mergeGateLayers_valid _ _ _ (CheckExtractionGate.checkGateLayers_valid _ _ _) hv hsep
    · rw [checkBatchLayers, mergeGateLayers_product op _ _ (fun g hg h hh => g.commute_of_disjoint h (hsep g hg h hh)),
        CheckExtractionGate.checkGateLayers_product, hp]
      rfl

theorem checkBatchLayers_bounds (order : List κ) (w : ℕ) (hw : ∀ a, (hammingSupport (row a)).card ≤ w) :
    (checkBatchLayers flag xType row order).flatten.length ≤ (w + 2) * order.length ∧
      (checkBatchLayers flag xType row order).length ≤ w + 2 := by
  induction order with
  | nil => simp [checkBatchLayers]
  | cons a as ih =>
    have h := CheckExtractionGate.checkGateLayers_resources (flag a) (xType a) (row a)
    simp only [checkBatchLayers, mergeGateLayers_size, mergeGateLayers_depth, List.length_cons, h.1, h.2]
    rw [Nat.mul_succ, max_le_iff]
    exact ⟨by have ha := hw a; omega, by have ha := hw a; omega, ih.2⟩

variable [Fintype κ] [DecidableEq κ] {d : ℕ} (color : κ → Fin d)

def checksOfColor (i : Fin d) : List κ := (Finset.univ.filter fun a => color a = i).toList

@[simp] theorem mem_checksOfColor (a : κ) (i : Fin d) : a ∈ checksOfColor color i ↔ color a = i := by
  simp [checksOfColor]

def coloredCheckOrder (is : List (Fin d)) : List κ := is.flatMap (checksOfColor color)

@[simp] theorem mem_coloredCheckOrder (is : List (Fin d)) (a : κ) : a ∈ coloredCheckOrder color is ↔ color a ∈ is := by
  simp [coloredCheckOrder, List.mem_flatMap]

theorem coloredCheckOrder_nodup (is : List (Fin d)) (hn : is.Nodup) : (coloredCheckOrder color is).Nodup := by
  induction is with
  | nil => simp [coloredCheckOrder]
  | cons i is ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    rw [coloredCheckOrder, List.flatMap_cons, List.nodup_append]
    refine ⟨Finset.nodup_toList _, ih hn, ?_⟩
    intro a ha b hb he
    subst b
    exact hnot (((mem_checksOfColor color a i).mp ha) ▸ (mem_coloredCheckOrder color is a).mp hb)

def coloredExtractionLayers (is : List (Fin d)) : List (List Gate) :=
  is.flatMap fun i => checkBatchLayers flag xType row (checksOfColor color i)

theorem coloredExtractionLayers_correct (is : List (Fin d))
    (hc : ∀ a b, a ≠ b → color a = color b → Disjoint (hammingSupport (row a)) (hammingSupport (row b))) :
    (∀ layer ∈ coloredExtractionLayers flag xType row color is, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      ((((coloredExtractionLayers flag xType row color is).flatten).map op).prod) =
        ((coloredCheckOrder color is).map fun a => extractNativeCheck (flag a) (purePauliOperator (xType a) (row a))).prod := by
  induction is with
  | nil => simp [coloredExtractionLayers, coloredCheckOrder]
  | cons i is ih =>
    have h := checkBatchLayers_correct flag xType row (checksOfColor color i) (Finset.nodup_toList _)
      (fun a ha b hb hab => hc a b hab (((mem_checksOfColor color a i).mp ha).trans ((mem_checksOfColor color b i).mp hb).symm))
    constructor
    · intro l hl
      rcases List.mem_append.mp hl with hi | hi
      · exact h.1 l hi
      · exact ih.1 l hi
    · have he := ih.2
      unfold coloredExtractionLayers coloredCheckOrder at he
      simp only [coloredExtractionLayers, coloredCheckOrder, List.flatMap_cons, List.flatten_append,
        List.map_append, List.prod_append, h.2, he]

theorem coloredExtractionLayers_bounds (is : List (Fin d)) (w : ℕ) (hw : ∀ a, (hammingSupport (row a)).card ≤ w) :
    (coloredExtractionLayers flag xType row color is).flatten.length ≤ (w + 2) * (coloredCheckOrder color is).length ∧
      (coloredExtractionLayers flag xType row color is).length ≤ (w + 2) * is.length := by
  induction is with
  | nil => simp [coloredExtractionLayers, coloredCheckOrder]
  | cons i is ih =>
    have h := checkBatchLayers_bounds flag xType row (checksOfColor color i) w hw
    constructor
    · change ((checkBatchLayers flag xType row (checksOfColor color i)) ++
          coloredExtractionLayers flag xType row color is).flatten.length ≤
        (w + 2) * (checksOfColor color i ++ coloredCheckOrder color is).length
      rw [List.flatten_append, List.length_append, List.length_append, Nat.mul_add]
      exact Nat.add_le_add h.1 ih.1
    · change ((checkBatchLayers flag xType row (checksOfColor color i)) ++
          coloredExtractionLayers flag xType row color is).length ≤ (w + 2) * (is.length + 1)
      rw [List.length_append, Nat.mul_succ, add_comm ((w + 2) * is.length)]
      exact Nat.add_le_add h.2 ih.2

section Erasure

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem extractionProduct_on_eigenstate (S : κ → Module.End ℂ V) (order : List κ)
    (r : Bits F) (s : Bits κ) (v : V) (hv : ∀ a, S a v = binaryPhaseScalar (s a) • v) :
    ((order.map fun a => extractNativeCheck (flag a) (S a)).prod) (ket F r ⊗ₜ[ℂ] v) =
      ket F (order.foldr (fun a w => flagReadoutWord (flag a) (s a) w) r) ⊗ₜ[ℂ] v := by
  induction order with
  | nil => rfl
  | cons a tail ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, List.foldr_cons]
    exact extractNativeCheck_on_eigenstate _ _ _ _ _ (hv a)

private theorem foldr_erase_filled_flags (order : List κ) (hn : order.Nodup) (r : Bits F) (s : Bits κ)
    (hr : ∀ a, r (flag a) = s a) (p : F) :
    (order.foldr (fun a w => flagReadoutWord (flag a) (s a) w) r) p =
      if p ∈ order.map flag then 0 else r p := by
  induction order with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    rw [List.foldr_cons, flagReadoutWord_apply, ih ht]
    by_cases hp : p = flag a
    · subst p
      have hm : flag a ∉ tail.map flag := by
        rintro he
        obtain ⟨b, hb, hba⟩ := List.mem_map.mp he
        exact ha ((flag.injective hba) ▸ hb)
      simp [hm, hr, bit_add_self]
    · simp [hp]

/-- Extraction clears the filled flags and preserves every clean auxiliary wire. -/
theorem extractionProduct_erase (S : κ → Module.End ℂ V) (order : List κ)
    (hn : order.Nodup) (hall : ∀ a, a ∈ order) (r : Bits F) (s : Bits κ) (v : V)
    (hr : ∀ a, r (flag a) = s a) (hzero : ∀ p ∉ Set.range flag, r p = 0)
    (hv : ∀ a, S a v = binaryPhaseScalar (s a) • v) :
    ((order.map fun a => extractNativeCheck (flag a) (S a)).prod) (ket F r ⊗ₜ[ℂ] v) = ket F 0 ⊗ₜ[ℂ] v := by
  rw [extractionProduct_on_eigenstate flag S order r s v hv]
  congr 2
  funext p
  rw [foldr_erase_filled_flags flag order hn r s hr]
  by_cases hp : p ∈ order.map flag
  · rw [if_pos hp]
    rfl
  · rw [if_neg hp]
    apply hzero
    rintro ⟨a, rfl⟩
    exact hp (List.mem_map.mpr ⟨a, hall a, rfl⟩)

end Erasure

end

end QLDPCEncoding
