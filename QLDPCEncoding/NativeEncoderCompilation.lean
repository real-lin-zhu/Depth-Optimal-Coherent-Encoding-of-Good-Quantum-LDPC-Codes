import QLDPCEncoding.OrderedNativeEncoder

/-!
# Compiling the native encoder from fixed local inputs

The two inverse schedules are generated from local translation
coefficients, placed on the physical lines, and assembled with the local
gate lists and Hadamard sites. The only moving address operations used
by the compiler are the supplied multiplication and inversion.
-/

namespace QLDPCEncoding.NativeEncoderCompilation

open CNOTProgram
open OrderedNativeEncoder
open OrderedNativeShear (faceEquiv)

structure InverseListingData (A C I X : Type) where
  labelCount : ℕ
  rowCount : ℕ
  inputCount : ℕ
  labelOrder : Fin labelCount ≃ A
  rowOrder : Fin rowCount ≃ C
  inputOrder : Fin inputCount ≃ I
  generator : A → X
  normalizer : Matrix C C Bit

structure LocalInverseData (A C : Type) where
  layout : NativePivotLayout A C
  check : Matrix C A Bit
  localChange : Matrix A A Bit
  flip : A → A

section Local

variable {A B C D X K K' : Type} {n nA nB k k' : ℕ}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]

def emitLocalInverse (localData : LocalInverseData A C)
    (data : InverseListingData A C ↥localData.layout.inputLabels X) (order : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool) (T : ℕ) :
    List (List (CNOT (Wires (↥localData.layout.inputLabels × X) (C × X)))) :=
  OrderedInverseCircuit.emitNativeInverse data.rowOrder data.inputOrder data.labelOrder order
    data.generator localData.flip data.normalizer localData.check
    (localData.localChange.submatrix id localData.layout.second)
    (localData.localChange.submatrix id Subtype.val) mul inv right T

/-- Emit the physical circuit using local matrices, label choices and address arithmetic. -/
def emitFromLocal (leftLocalData : LocalInverseData A C) (rightLocalData : LocalInverseData B D)
    (left : InverseListingData A C ↥leftLocalData.layout.inputLabels X)
    (right : InverseListingData B D ↥rightLocalData.layout.inputLabels X)
    (addresses : Fin n ≃ X) (mul : X → X → X) (inv : X → X) (jA jB : ℕ)
    (leftFibers : Fin nA ≃ B × X) (rightFibers : Fin nB ≃ A × X)
    (rowOrder : Fin k ≃ K) (rowPair : K × Bool ≃ B)
    (colOrder : Fin k' ≃ K') (colPair : K' × Bool ≃ A)
    (leftLocal : List (CNOT A)) (rightLocal : List (CNOT B)) :
    List (Face A B X) × List (List (CNOT (Face A B X))) :=
  (emitHadamardsFromLayout leftLocalData.layout rightLocalData.layout left.labelOrder
      right.labelOrder addresses,
    emitCNOTsFromLayout leftLocalData.layout rightLocalData.layout leftFibers rightFibers
      rowOrder rowPair colOrder colPair (emitLocalInverse leftLocalData left addresses mul inv false (2 ^ jA))
      (emitLocalInverse rightLocalData right addresses mul inv true (2 ^ jB)) leftLocal rightLocal)

end Local

variable {A B C D G X K K' : Type} {n nA nB k k' : ℕ}
  [Group G] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq X]
  {L : PairedLabels A G} {R : PairedLabels B G} {H : Matrix C A Bit} {J : Matrix D B Bit}

def ofPivot (P : SystematicNativePivot L H) : LocalInverseData A C :=
  ⟨P.layout, H, P.localChange.val, L.inverse⟩

private abbrev emitInverse (P : SystematicNativePivot L H)
    (data : InverseListingData A C ↥P.inputLabels X) (order : Fin n ≃ X)
    (mul : X → X → X) (inv : X → X) (right : Bool) (T : ℕ) :
    List (List (CNOT (Wires (↥P.inputLabels × X) (C × X)))) :=
  emitLocalInverse (ofPivot P) data order mul inv right T

private theorem valid_before_relabelling {U V : Type} (d : U ↪ V) (layers : List (List (CNOT U)))
    (h : CNOT.ValidLayers (CNOT.embedLayers d layers)) : CNOT.ValidLayers layers := by
  intro l hl
  have hv := h (l.map (CNOT.embed d)) (List.mem_map.mpr ⟨l, hl, rfl⟩)
  rw [List.pairwise_map] at hv
  exact hv.imp fun h' => ⟨fun he => h'.1 (congrArg d he), fun he => h'.2.1 (congrArg d he),
    fun he => h'.2.2.1 (congrArg d he), fun he => h'.2.2.2 (congrArg d he)⟩

def InverseListingData.AgreesWith (P : SystematicNativePivot L H)
    (data : InverseListingData A C ↥P.inputLabels X) (decode : X ≃ G) : Prop :=
  (∀ a, decode (data.generator a) = L.generator a) ∧
    data.normalizer * ((H.submatrix id L.inverse) * P.localChange.val.submatrix id P.second) = 1

section OneDirection

variable [Fintype G] [DecidableEq G]

private theorem checked_inverse (P : SystematicNativePivot L H)
    (data : InverseListingData A C ↥P.inputLabels X) (order : Fin n ≃ X) (decode : X ≃ G)
    (hd : InverseListingData.AgreesWith P data decode) (mul : X → X → X) (inv : X → X)
    (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹) (right : Bool) (T : ℕ) :
    CNOT.ValidLayers (emitInverse P data order mul inv right T) ∧
      ∀ x, CNOT.run (CNOT.embedLayers (OrderedInverseCircuit.wireEquiv decode).toEmbedding
        (emitInverse P data order mul inv right T)).flatten x =
        wirePermutation (if right then rightTranslationInverseAdder P.pivot P.loadBlock T
          else P.inverseProgram T) x := by
  constructor
  · apply valid_before_relabelling (OrderedInverseCircuit.wireEquiv decode).toEmbedding
    unfold emitInverse emitLocalInverse OrderedInverseCircuit.emitNativeInverse
      OrderedInverseCircuit.emitSchedule
    exact OrderedInverseCircuit.decoded_layers_valid data.rowOrder order mul inv right decode hmul hinv _
  · intro x
    exact OrderedInverseCircuit.run_emitNativeInverse P data.rowOrder data.inputOrder data.labelOrder order
      data.generator data.normalizer hd.2 mul inv right decode hd.1 hmul hinv T x

end OneDirection

variable (P : SystematicNativePivot L H) (Q : SystematicNativePivot R.reverseTranslations J)
  (left : InverseListingData A C ↥P.inputLabels X) (right : InverseListingData B D ↥Q.inputLabels X)
  (addresses : Fin n ≃ X) (mul : X → X → X) (inv : X → X) (jA jB : ℕ)
  (leftFibers : Fin nA ≃ B × X) (rightFibers : Fin nB ≃ A × X)
  (rowOrder : Fin k ≃ K) (rowPair : K × Bool ≃ B)
  (colOrder : Fin k' ≃ K') (colPair : K' × Bool ≃ A)
  (leftLocal : List (CNOT A)) (rightLocal : List (CNOT B))

/-- Emit the initial layer of Hadamards and the ordered CNOT layers. -/
def emit : List (Face A B X) × List (List (CNOT (Face A B X))) :=
  emitFromLocal (ofPivot P) (ofPivot Q) left right addresses mul inv jA jB
    leftFibers rightFibers rowOrder rowPair colOrder colPair leftLocal rightLocal

variable [Fintype G] [DecidableEq G] [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']

def MatchesNormalizer (decode : X ≃ G) (output : List (Face A B X) × List (List (CNOT (Face A B X)))) :
    Prop :=
  (∀ p, p ∈ output.1.map (faceEquiv decode) ↔ p ∈ systematicXSites P Q) ∧
    output.1.Nodup ∧ CNOT.ValidLayers output.2 ∧
    CNOT.linearRun (CNOT.embedLayers (faceEquiv decode).toEmbedding output.2).flatten =
      (systematicNormalizer P Q).symm.toLinearMap

/-- The compiled gate lists give the systematic Hadamard sites and
implement the entire native encoder permutation. -/
theorem emit_spec (decode : X ≃ G)
    (hleft : InverseListingData.AgreesWith P left decode) (hright : InverseListingData.AgreesWith Q right decode)
    (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹)
    (hG : IsPGroup 2 G)
    (htA : inversePeriodBound G (Fintype.card C) (2 ^ jA))
    (htB : inversePeriodBound G (Fintype.card D) (2 ^ jB))
    (hcA : ∀ x, CNOT.run leftLocal x = (P.localChange⁻¹).val.mulVec x)
    (hcB : ∀ x, CNOT.run rightLocal x = Q.localChange.val.mulVec x) :
    MatchesNormalizer P Q decode (emit P Q left right addresses mul inv jA jB leftFibers rightFibers
      rowOrder rowPair colOrder colPair leftLocal rightLocal) := by
  have ha := checked_inverse P left addresses decode hleft mul inv hmul hinv false (2 ^ jA)
  have hb := checked_inverse Q right addresses decode hright mul inv hmul hinv true (2 ^ jB)
  refine ⟨mem_decoded_hadamards P Q decode left.labelOrder right.labelOrder addresses,
    emitHadamards_nodup P Q left.labelOrder right.labelOrder addresses, ?_, ?_⟩
  · exact emitCNOTs_valid P Q leftFibers rightFibers rowOrder rowPair colOrder colPair
      _ _ leftLocal rightLocal ha.1 hb.1
  · exact run_emitCNOTs P Q leftFibers rightFibers rowOrder rowPair colOrder colPair
      _ _ leftLocal rightLocal decode hG jA jB htA htB ha.2 hb.2 hcA hcB

/-- The static data can be certified using the pivots of the current group. -/
theorem emitFromLocal_spec (leftData : LocalInverseData A C) (rightData : LocalInverseData B D)
    (leftRows : InverseListingData A C ↥leftData.layout.inputLabels X)
    (rightRows : InverseListingData B D ↥rightData.layout.inputLabels X) (decode : X ≃ G)
    (hleft : leftData = ofPivot P) (hright : rightData = ofPivot Q)
    (hgenL : ∀ a, decode (leftRows.generator a) = L.generator a)
    (hgenR : ∀ b, decode (rightRows.generator b) = R.reverseTranslations.generator b)
    (hNL : leftRows.normalizer * ((H.submatrix id L.inverse) *
      P.localChange.val.submatrix id P.second) = 1)
    (hNR : rightRows.normalizer * ((J.submatrix id R.inverse) *
      Q.localChange.val.submatrix id Q.second) = 1)
    (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
    (hinv : ∀ x, decode (inv x) = (decode x)⁻¹)
    (hG : IsPGroup 2 G)
    (htA : inversePeriodBound G (Fintype.card C) (2 ^ jA))
    (htB : inversePeriodBound G (Fintype.card D) (2 ^ jB))
    (hcA : ∀ x, CNOT.run leftLocal x = (P.localChange⁻¹).val.mulVec x)
    (hcB : ∀ x, CNOT.run rightLocal x = Q.localChange.val.mulVec x) :
    MatchesNormalizer P Q decode (emitFromLocal leftData rightData leftRows rightRows addresses mul inv jA jB
      leftFibers rightFibers rowOrder rowPair colOrder colPair leftLocal rightLocal) := by
  subst leftData
  subst rightData
  exact emit_spec P Q leftRows rightRows addresses mul inv jA jB leftFibers rightFibers
    rowOrder rowPair colOrder colPair leftLocal rightLocal decode ⟨hgenL, hNL⟩ ⟨hgenR, hNR⟩
    hmul hinv hG htA htB hcA hcB

end QLDPCEncoding.NativeEncoderCompilation
