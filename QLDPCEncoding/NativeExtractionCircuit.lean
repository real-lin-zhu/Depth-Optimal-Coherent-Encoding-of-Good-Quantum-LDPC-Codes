import QLDPCEncoding.ColoredExtraction
import QLDPCEncoding.NativeCheckColoring

/-!
# A bounded-depth schedule for the native check erasure

The actual check supports give a bounded coloring. The verified gate
list acts on the original flags, with arbitrary extra workspace wires.
-/

namespace QLDPCEncoding

open QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics

noncomputable section

set_option synthInstance.maxSize 1024

variable {A B C D E F G Flag : Type} [Group G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype Flag]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]
  [DecidableEq G] [DecidableEq Flag]
variable (L : PairedLabels A G) (R : PairedLabels B G) (H : Matrix C A Bit) (J : Matrix D B Bit)
variable (KA : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
  (KB : Module.Basis F Bit (LinearMap.ker J.mulVecLin))

local notation "Σs" => NativeSyndromeSites E D C F G

private def nativeCheckXType : Σs → Bool := Sum.elim (fun _ => false) fun _ => true

private def nativeCheckWord : Σs → Bits (Face A B G) :=
  Sum.elim (parityCheckRow (nativeZChecks L R H J KA)) (parityCheckRow (nativeXChecks L R H J KB))

private theorem nativeCheckWord_support (a : Σs) :
    hammingSupport (nativeCheckWord L R H J KA KB a) = nativeCheckSupport L R H J KA KB a := by
  cases a <;> rfl

private theorem nativeCheckWord_operator (a : Σs) :
    purePauliOperator (nativeCheckXType a) (nativeCheckWord L R H J KA KB a) =
      toQubitOperator (binaryCSSParityCheckGenerators (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) a) := by
  cases a <;> rfl

/-- The schedule uses at most `w+2` layers per color, with no repeated check. -/
theorem exists_nativeExtractionLayers (flag : Σs ↪ Flag) :
    let w := Fintype.card A * Fintype.card B
    let d := 2 * Fintype.card E * Fintype.card D + 2 * Fintype.card C * Fintype.card F
    ∃ (layers : List (List (CheckExtractionGate Flag (Face A B G)))) (order : List Σs),
      (∀ layer ∈ layers, layer.Pairwise (fun g h => Disjoint g.wires h.wires)) ∧
      order.Nodup ∧ (∀ a, a ∈ order) ∧
      (layers.flatten.map CheckExtractionGate.operator).prod =
        (order.map fun a => extractNativeCheck (flag a) (toQubitOperator
          (binaryCSSParityCheckGenerators (nativeZChecks L R H J KA) (nativeXChecks L R H J KB) a))).prod ∧
      layers.flatten.length ≤ (w + 2) * Fintype.card Σs ∧ layers.length ≤ (w + 2) * (w * d + 1) := by
  dsimp only
  obtain ⟨color, hd⟩ := exists_nativeCheckColoring L R H J KA KB
  let is := (Finset.univ : Finset (Fin (Fintype.card A * Fintype.card B *
    (2 * Fintype.card E * Fintype.card D + 2 * Fintype.card C * Fintype.card F) + 1))).toList
  let order := coloredCheckOrder color is
  let word := nativeCheckWord L R H J KA KB
  let layers := coloredExtractionLayers flag nativeCheckXType word color is
  have hn : order.Nodup := coloredCheckOrder_nodup color is (Finset.nodup_toList _)
  have hall : ∀ a, a ∈ order := fun a => (mem_coloredCheckOrder color is a).mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hcard : order.length = Fintype.card Σs := by
    have he : order.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (hall a)
    rw [← List.toFinset_card_of_nodup hn, he, Finset.card_univ]
  have hs (a : Σs) : hammingSupport (word a) = nativeCheckSupport L R H J KA KB a := nativeCheckWord_support L R H J KA KB a
  have hvalid := coloredExtractionLayers_correct flag nativeCheckXType word color is (fun a b hn' he => by
    rw [hs a, hs b]
    exact hd a b hn' he)
  have hres := coloredExtractionLayers_bounds flag nativeCheckXType word color is _ (fun a =>
    (congrArg Finset.card (hs a)).le.trans (nativeCheckSupport_card_le L R H J KA KB a))
  refine ⟨layers, order, hvalid.1, hn, hall, ?_, ?_, ?_⟩
  · refine hvalid.2.trans ?_
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    exact congrArg (extractNativeCheck (flag a)) (nativeCheckWord_operator L R H J KA KB a)
  · exact hres.1.trans (congrArg (fun m => (Fintype.card A * Fintype.card B + 2) * m) hcard).le
  · simpa only [is, Finset.length_toList, Finset.card_univ, Fintype.card_fin] using hres.2

end

end QLDPCEncoding
