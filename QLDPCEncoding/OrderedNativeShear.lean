import QLDPCEncoding.NativePivotLayout
import QLDPCEncoding.OrderedInverseCircuit
import QLDPCEncoding.OrderedLineCircuit
import QLDPCEncoding.SystematicShearCircuit

/-!
# Addressed inverse shears on the physical block

The first and second pivot labels are disjoint. On the partner line they
provide the two workspace banks, with the group address left in place.
Consequently the placement is computed from local labels and the address
of the gate. Its action agrees with the native left and right shears.
-/

namespace QLDPCEncoding.OrderedNativeShear

open CNOTProgram

variable {A B J G X K : Type} {n : ℕ}
  [Fintype A] [Fintype J] [DecidableEq A]

namespace Layout

variable (P : NativePivotLayout A J)

private def firstInComplement : J ↪ ↥P.inputLabels where
  toFun j := ⟨P.first j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro h
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp h
    exact P.disjoint q ⟨j, hq.symm⟩⟩⟩
  inj' := fun _ _ h => P.first.injective (congrArg Subtype.val h)

/-- Use whole first-pivot and second-pivot label blocks for the workspace. -/
def workspace (Y : Type) : Bool × (J × Y) ↪ (↥P.inputLabels × Y) ⊕ (J × Y) where
  toFun
    | (false, p) => .inl (((firstInComplement P).prodMap (Function.Embedding.refl Y)) p)
    | (true, p) => .inr p
  inj' := by
    rintro ⟨b, p⟩ ⟨b', q⟩ h
    cases b <;> cases b'
    · exact Prod.ext rfl (((firstInComplement P).prodMap (Function.Embedding.refl Y)).injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact Prod.ext rfl (Sum.inr.inj h)

private theorem complement_ne_second (a : ↥P.inputLabels) (j : J) : a.val ≠ P.second j := by
  intro h
  exact (Finset.mem_sdiff.mp a.property).2
    (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, h.symm⟩)

private def physicalLabel : (↥P.inputLabels ⊕ J) ↪ A where
  toFun := Sum.elim Subtype.val P.second
  inj' := by
    rintro (a | j) (b | k) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (complement_ne_second P a k h).elim
    · exact (complement_ne_second P b j h.symm).elim
    · exact congrArg Sum.inr (P.second.injective h)

private def physicalLine (Y : Type) : (↥P.inputLabels × Y) ⊕ (J × Y) ↪ A × Y :=
  (Equiv.sumProdDistrib ↥P.inputLabels J Y).symm.toEmbedding.trans
    ((physicalLabel P).prodMap (Function.Embedding.refl Y))

private def leftFaceOrder (Y : Type) : B × (A × Y) ≃ Face A B Y where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def placeLeft (Y : Type) : B × ((↥P.inputLabels × Y) ⊕ (J × Y)) ↪ Face A B Y :=
  ((Function.Embedding.refl B).prodMap (physicalLine P Y)).trans (leftFaceOrder Y).toEmbedding

def placeRight (Y : Type) : B × ((↥P.inputLabels × Y) ⊕ (J × Y)) ↪ Face B A Y :=
  (Function.Embedding.refl B).prodMap (physicalLine P Y)

def emitLeft (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    List (List (CNOT (Face A B X))) :=
  CNOT.embedLayers (placeLeft P X) (OrderedLineCircuit.emitLines order pair (workspace P X) layers)

def emitRight (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    List (List (CNOT (Face B A X))) :=
  CNOT.embedLayers (placeRight P X) (OrderedLineCircuit.emitLines order pair (workspace P X) layers)

theorem left_depth (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitLeft P order pair layers).length = 2 * layers.length := by
  rw [emitLeft, CNOT.embedLayers_depth, OrderedLineCircuit.emitLines_depth]

theorem right_depth (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitRight P order pair layers).length = 2 * layers.length := by
  rw [emitRight, CNOT.embedLayers_depth, OrderedLineCircuit.emitLines_depth]

theorem left_gateCount (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitLeft P order pair layers).flatten.length = 2 * n * layers.flatten.length := by
  rw [emitLeft, CNOT.embedLayers_gateCount, OrderedLineCircuit.emitLines_gateCount]

theorem right_gateCount (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitRight P order pair layers).flatten.length = 2 * n * layers.flatten.length := by
  rw [emitRight, CNOT.embedLayers_gateCount, OrderedLineCircuit.emitLines_gateCount]

end Layout

variable [Group G] [DecidableEq J]
  {L : PairedLabels A G} {H : Matrix J A Bit}
  (P : SystematicNativePivot L H)

abbrev workspace (Y : Type) : Bool × (J × Y) ↪ (↥P.inputLabels × Y) ⊕ (J × Y) :=
  Layout.workspace P.layout Y

abbrev emitLeft (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    List (List (CNOT (Face A B X))) :=
  Layout.emitLeft P.layout order pair layers

abbrev emitRight (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    List (List (CNOT (Face B A X))) :=
  Layout.emitRight P.layout order pair layers

theorem left_depth (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitLeft P order pair layers).length = 2 * layers.length :=
  Layout.left_depth P.layout order pair layers

theorem right_depth (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitRight P order pair layers).length = 2 * layers.length :=
  Layout.right_depth P.layout order pair layers

theorem left_gateCount (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitLeft P order pair layers).flatten.length = 2 * n * layers.flatten.length :=
  Layout.left_gateCount P.layout order pair layers

theorem right_gateCount (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    (emitRight P order pair layers).flatten.length = 2 * n * layers.flatten.length :=
  Layout.right_gateCount P.layout order pair layers

def faceEquiv {U V : Type} (decode : X ≃ G) : Face U V X ≃ Face U V G :=
  (Equiv.refl U).prodCongr ((Equiv.refl V).prodCongr decode)

private def lineEquiv (decode : X ≃ G) :
    B × ((↥P.inputLabels × X) ⊕ (J × X)) ≃ B × ((↥P.inputLabels × G) ⊕ (J × G)) :=
  (Equiv.refl B).prodCongr
    (((Equiv.refl ↥P.inputLabels).prodCongr decode).sumCongr ((Equiv.refl J).prodCongr decode))

private theorem decode_left (decode : X ≃ G) (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    CNOT.embedLayers (faceEquiv decode).toEmbedding (emitLeft P order pair layers) =
      CNOT.embedLayers (Layout.placeLeft P.layout G) (CNOT.embedLayers (lineEquiv P decode).toEmbedding
        (OrderedLineCircuit.emitLines order pair (workspace P X) layers)) := by
  have h : (Layout.placeLeft P.layout X).trans (faceEquiv (U := A) (V := B) decode).toEmbedding =
      (lineEquiv P decode).toEmbedding.trans (Layout.placeLeft P.layout G) := by
    apply Function.Embedding.ext
    rintro ⟨b, w⟩
    cases w <;> rfl
  let placed := OrderedLineCircuit.emitLines order pair (workspace P X) layers
  calc
    _ = CNOT.embedLayers ((Layout.placeLeft P.layout X).trans (faceEquiv decode).toEmbedding) placed :=
      OrderedLineCircuit.embedLayers_comp _ _ placed
    _ = CNOT.embedLayers ((lineEquiv P decode).toEmbedding.trans (Layout.placeLeft P.layout G)) placed :=
      congrArg (fun d => CNOT.embedLayers d placed) h
    _ = _ := (OrderedLineCircuit.embedLayers_comp (lineEquiv P decode).toEmbedding
      (Layout.placeLeft P.layout G) placed).symm

private theorem decode_right (decode : X ≃ G) (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X))))) :
    CNOT.embedLayers (faceEquiv decode).toEmbedding (emitRight P order pair layers) =
      CNOT.embedLayers (Layout.placeRight P.layout G) (CNOT.embedLayers (lineEquiv P decode).toEmbedding
        (OrderedLineCircuit.emitLines order pair (workspace P X) layers)) := by
  have h : (Layout.placeRight P.layout X).trans (faceEquiv (U := B) (V := A) decode).toEmbedding =
      (lineEquiv P decode).toEmbedding.trans (Layout.placeRight P.layout G) := by
    apply Function.Embedding.ext
    rintro ⟨b, w⟩
    cases w <;> rfl
  let placed := OrderedLineCircuit.emitLines order pair (workspace P X) layers
  calc
    _ = CNOT.embedLayers ((Layout.placeRight P.layout X).trans (faceEquiv decode).toEmbedding) placed :=
      OrderedLineCircuit.embedLayers_comp _ _ placed
    _ = CNOT.embedLayers ((lineEquiv P decode).toEmbedding.trans (Layout.placeRight P.layout G)) placed :=
      congrArg (fun d => CNOT.embedLayers d placed) h
    _ = _ := (OrderedLineCircuit.embedLayers_comp (lineEquiv P decode).toEmbedding
      (Layout.placeRight P.layout G) placed).symm

variable [Fintype K] [Fintype B] [Fintype G] [DecidableEq B] [DecidableEq G]
  [DecidableEq K]

private theorem run_lines (decode : X ≃ G) (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X)))))
    (p : CNOTProgram (↥P.inputLabels × G) (J × G))
    (h : ∀ x, CNOT.run (CNOT.embedLayers (OrderedInverseCircuit.wireEquiv decode).toEmbedding
      layers).flatten x = wirePermutation p x)
    (V : Line ↥P.inputLabels G →ₗ[Bit] Line J G) (M : Line J G ≃ₗ[Bit] Line J G)
    (hp : ∀ x y w, run p (x, y, w) = (x, y + M.symm (V x), w))
    (s : Bits (B × ((↥P.inputLabels × G) ⊕ (J × G)))) :
    CNOT.run (CNOT.embedLayers (lineEquiv P decode).toEmbedding
      (OrderedLineCircuit.emitLines order pair (workspace P X) layers)).flatten s =
      fun q => updatedLine V M (fun w => s (q.1, w)) q.2 := by
  let f := (Equiv.refl ↥P.inputLabels).prodCongr decode
  let g := (Equiv.refl J).prodCongr decode
  have hw b j : (f.sumCongr g) (workspace P X (b, j)) = workspace P G (b, g j) := by
    cases b <;> rfl
  change CNOT.run (CNOT.embedLayers ((Equiv.refl B).prodCongr (f.sumCongr g)).toEmbedding
    (OrderedLineCircuit.emitLines order pair (workspace P X) layers)).flatten s = _
  rw [OrderedLineCircuit.emitLines_natural order pair f g (workspace P X) (workspace P G) hw]
  have h' (x : Bits (Wires (↥P.inputLabels × G) (J × G))) :
      CNOT.run (CNOT.embedLayers (f.sumCongr (g.sumCongr (g.sumCongr g))).toEmbedding layers).flatten x =
        CNOT.run p.emit.flatten x := (h x).trans (run_emit p x).symm
  rw [OrderedLineCircuit.run_emitLines_eq order pair (workspace P G) _ p.emit h']
  exact run_lineSchedule_forward pair (workspace P G) p V M hp s

/-- Left translation layers on the paired rows implement the native left shear. -/
theorem run_left (decode : X ≃ G) (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X)))))
    (hG : IsPGroup 2 G) (j : ℕ) (ht : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (h : ∀ x, CNOT.run (CNOT.embedLayers (OrderedInverseCircuit.wireEquiv decode).toEmbedding
      layers).flatten x = wirePermutation (P.inverseProgram (2 ^ j)) x) :
    CNOT.linearRun (CNOT.embedLayers (faceEquiv decode).toEmbedding
      (emitLeft P order pair layers)).flatten = leftLine (regularLine P.shearUnit.val) := by
  apply LinearMap.ext
  intro x
  rw [CNOT.linearRun_apply, decode_left]
  let place := ((Equiv.refl B).prodCongr P.splitWires).trans (Layout.leftFaceOrder G)
  funext w
  obtain ⟨⟨b, u⟩, rfl⟩ := place.surjective w
  let ls := CNOT.embedLayers (lineEquiv P decode).toEmbedding
    (OrderedLineCircuit.emitLines order pair (workspace P X) layers)
  have hplace := congrFun (CNOT.run_embedLayers_equiv place ls x) (b, u)
  have hline := run_lines P decode order pair layers (P.inverseProgram (2 ^ j)) h
    (regularLine P.loadBlock) (regularLineUnit P.pivot) (P.run_inverseProgram hG j ht) (x ∘ place)
  exact hplace.trans ((congrFun hline (b, u)).trans
    (congrFun (P.leftShear_split (fun q => x (q.1, b, q.2))) u).symm)

/-- Right translation layers on the paired columns implement the native right shear. -/
theorem run_right (decode : X ≃ G) (order : Fin n ≃ K) (pair : K × Bool ≃ B)
    (layers : List (List (CNOT (Wires (↥P.inputLabels × X) (J × X)))))
    (hG : IsPGroup 2 G) (j : ℕ) (ht : inversePeriodBound G (Fintype.card J) (2 ^ j))
    (h : ∀ x, CNOT.run (CNOT.embedLayers (OrderedInverseCircuit.wireEquiv decode).toEmbedding
      layers).flatten x =
        wirePermutation (rightTranslationInverseAdder P.pivot P.loadBlock (2 ^ j)) x) :
    CNOT.linearRun (CNOT.embedLayers (faceEquiv decode).toEmbedding
      (emitRight P order pair layers)).flatten = rightLine (rightRegularLine P.shearUnit.val) := by
  apply LinearMap.ext
  intro x
  rw [CNOT.linearRun_apply, decode_right]
  let place := (Equiv.refl B).prodCongr P.splitWires
  funext w
  obtain ⟨⟨b, u⟩, rfl⟩ := place.surjective w
  let ls := CNOT.embedLayers (lineEquiv P decode).toEmbedding
    (OrderedLineCircuit.emitLines order pair (workspace P X) layers)
  have hplace := congrFun (CNOT.run_embedLayers_equiv place ls x) (b, u)
  have hline := run_lines P decode order pair layers
    (rightTranslationInverseAdder P.pivot P.loadBlock (2 ^ j)) h
    (rightRegularLine P.loadBlock) (rightRegularLineUnit P.pivot)
    (run_rightTranslationInverseAdder P.pivot P.loadBlock hG j ht) (x ∘ place)
  exact hplace.trans ((congrFun hline (b, u)).trans
    (congrFun (P.rightShear_split (fun q => x (b, q.1, q.2))) u).symm)

end QLDPCEncoding.OrderedNativeShear
