import QLDPCEncoding.NativeCheckEmission
import QLDPCEncoding.NativeOrderedTerms

/-!
# Listing all native check rows

A row is indexed by its corner class, local labels and packed group address.
The two lists use the literal X and Z corner conventions and enumerate
every row once. The support of each row uses the same face addresses
as the circuit compiler.
-/

namespace QLDPCEncoding.OrderedNativeChecks

open NativeCheckEmission (support decodeFace)
open OrderedTranslationTerms (enumerate enumerate_nodup mem_enumerate)
open QEC.Coding

variable {A B C D E F X : Type} {a b c d e f n m : ℕ}

def checkOrder (u : Fin c ≃ C) (v : Fin d ≃ D) (addresses : Fin n ≃ X) :
    Fin (2 * (c * (d * n))) ≃ Bool × Face C D X :=
  finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (finProdFinEquiv.symm.trans
    (u.prodCongr (finProdFinEquiv.symm.trans (v.prodCongr addresses)))))

variable (mul : X → X → X) (genL : A → X) (genR : B → X)
  (flipL : A → A) (flipR : B → B) (as : Fin a ≃ A) (bs : Fin b ≃ B)

def rowSupport (corner : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits B)
    (i : Bool × Face C D X) : List (Face A B X) :=
  let sides := corner i.1
  support mul genL genR flipL flipR (enumerate as) (enumerate bs) sides.1 sides.2 i.2.2.2
    (u i.2.1) (v i.2.2.1)

def emitRows (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) : List ((Bool × Face C D X) × List (Face A B X)) :=
  (enumerate order).map fun i => (i, rowSupport mul genL genR flipL flipR as bs corner u v i)

theorem emitRows_indices (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    (emitRows mul genL genR flipL flipR as bs order corner u v).map Prod.fst = enumerate order := by
  simp [emitRows, Function.comp_def]

theorem emitRows_indices_nodup (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    ((emitRows mul genL genR flipL flipR as bs order corner u v).map Prod.fst).Nodup := by
  rw [emitRows_indices]
  exact enumerate_nodup order

theorem length_emitRows (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    (emitRows mul genL genR flipL flipR as bs order corner u v).length = m := by
  simp [emitRows, enumerate]

theorem mem_emitRows (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) (i : Bool × Face C D X) (s : List (Face A B X)) :
    (i, s) ∈ emitRows mul genL genR flipL flipR as bs order corner u v ↔
      s = rowSupport mul genL genR flipL flipR as bs corner u v i := by
  unfold emitRows
  rw [List.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have hIndex := congrArg Prod.fst hj
    dsimp only at hIndex
    subst j
    exact (congrArg Prod.snd hj).symm
  · rintro rfl
    exact ⟨i, mem_enumerate order i, rfl⟩

def emitX (rows : Fin c ≃ C) (basis : Fin f ≃ F) (addresses : Fin n ≃ X)
    (H : Matrix C A Bit) (words : F → Bits B) :
    List ((Bool × Face C F X) × List (Face A B X)) :=
  emitRows mul genL genR flipL flipR as bs (checkOrder rows basis addresses) (fun h => (h, h)) H words

def emitZ (basis : Fin e ≃ E) (rows : Fin d ≃ D) (addresses : Fin n ≃ X)
    (words : E → Bits A) (J : Matrix D B Bit) :
    List ((Bool × Face E D X) × List (Face A B X)) :=
  emitRows mul genL genR flipL flipR as bs (checkOrder basis rows addresses) (fun h => (!h, h)) words J

def decodeIndex {U V G : Type} (decode : X → G) (i : Bool × Face U V X) :
    Bool × Face U V G :=
  (i.1, decodeFace decode i.2)

def MatchesChecks {G : Type} (decode : X → G)
    (rows : List ((Bool × Face C D X) × List (Face A B X)))
    (entry : (Bool × Face C D G) → Face A B G → Bit) : Prop :=
  (rows.map Prod.fst).Nodup ∧ (∀ i, ∃ s, (i, s) ∈ rows) ∧
    ∀ i s, (i, s) ∈ rows → s.Nodup ∧
      ∀ p, p ∈ s.map (decodeFace decode) ↔ entry (decodeIndex decode i) p ≠ 0

theorem matchesChecks_of_row_spec {G : Type} (decode : X → G)
    (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) (entry : (Bool × Face C D G) → Face A B G → Bit)
    (h : ∀ i s, (i, s) ∈ emitRows mul genL genR flipL flipR as bs order corner u v → s.Nodup ∧
      ∀ p, p ∈ s.map (decodeFace decode) ↔ entry (decodeIndex decode i) p ≠ 0) :
    MatchesChecks decode (emitRows mul genL genR flipL flipR as bs order corner u v) entry := by
  refine ⟨emitRows_indices_nodup mul genL genR flipL flipR as bs order corner u v, ?_, h⟩
  intro i
  exact ⟨_, (mem_emitRows mul genL genR flipL flipR as bs order corner u v i _).mpr rfl⟩

section Comparison

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  (L : PairedLabels A G) (R : PairedLabels B G) (decode : X ≃ G)
  (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
  (hL : ∀ i, decode (genL i) = L.generator i)
  (hR : ∀ j, decode (genR j) = R.generator j)

include hmul hL hR

theorem emitX_row_spec [Fintype F] (H : Matrix C A Bit) (J : Matrix D B Bit)
    (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (rows : Fin c ≃ C)
    (basis : Fin f ≃ F) (addresses : Fin n ≃ X) (i : Bool × Face C F X)
    (s : List (Face A B X))
    (h : (i, s) ∈ emitX mul genL genR L.inverse R.inverse as bs rows basis addresses H
      (fun f => (K f).val)) :
    s.Nodup ∧ ∀ p : Face A B G, p ∈ s.map (decodeFace decode) ↔
      parityCheckRow (nativeXChecks L R H J K) (decodeIndex decode i) p ≠ 0 := by
  have hs := (mem_emitRows mul genL genR L.inverse R.inverse as bs
    (checkOrder rows basis addresses) (fun side => (side, side)) H (fun v => (K v).val) i s).mp h
  subst s
  rcases i with ⟨side, u, v, x⟩
  exact ⟨NativeCheckEmission.support_nodup L R decode mul genL genR hmul hL hR _ _
      (enumerate_nodup as) (enumerate_nodup bs) side side x (H u) (K v).val,
    fun p => NativeCheckEmission.mem_nativeX_iff L R decode mul genL genR hmul hL hR H J K _ _
      (mem_enumerate as) (mem_enumerate bs) side u v x p⟩

theorem emitZ_row_spec [Fintype E] (H : Matrix C A Bit) (J : Matrix D B Bit)
    (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (basis : Fin e ≃ E)
    (rows : Fin d ≃ D) (addresses : Fin n ≃ X) (i : Bool × Face E D X)
    (s : List (Face A B X))
    (h : (i, s) ∈ emitZ mul genL genR L.inverse R.inverse as bs basis rows addresses
      (fun e => (K e).val) J) :
    s.Nodup ∧ ∀ p : Face A B G, p ∈ s.map (decodeFace decode) ↔
      parityCheckRow (nativeZChecks L R H J K) (decodeIndex decode i) p ≠ 0 := by
  have hs := (mem_emitRows mul genL genR L.inverse R.inverse as bs
    (checkOrder basis rows addresses) (fun side => (!side, side)) (fun u => (K u).val) J i s).mp h
  subst s
  rcases i with ⟨side, u, v, x⟩
  exact ⟨NativeCheckEmission.support_nodup L R decode mul genL genR hmul hL hR _ _
      (enumerate_nodup as) (enumerate_nodup bs) (!side) side x (K u).val (J v),
    fun p => NativeCheckEmission.mem_nativeZ_iff L R decode mul genL genR hmul hL hR H J K _ _
      (mem_enumerate as) (mem_enumerate bs) side u v x p⟩

theorem emitX_spec [Fintype F] (H : Matrix C A Bit) (J : Matrix D B Bit)
    (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin)) (rows : Fin c ≃ C)
    (basis : Fin f ≃ F) (addresses : Fin n ≃ X) :
    MatchesChecks decode (emitX mul genL genR L.inverse R.inverse as bs rows basis addresses H
      (fun f => (K f).val)) (parityCheckRow (nativeXChecks L R H J K)) :=
  matchesChecks_of_row_spec mul genL genR L.inverse R.inverse as bs decode (checkOrder rows basis addresses)
    (fun h => (h, h)) H (fun f => (K f).val) _
    (emitX_row_spec mul genL genR as bs L R decode hmul hL hR H J K rows basis addresses)

theorem emitZ_spec [Fintype E] (H : Matrix C A Bit) (J : Matrix D B Bit)
    (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin)) (basis : Fin e ≃ E)
    (rows : Fin d ≃ D) (addresses : Fin n ≃ X) :
    MatchesChecks decode (emitZ mul genL genR L.inverse R.inverse as bs basis rows addresses
      (fun e => (K e).val) J) (parityCheckRow (nativeZChecks L R H J K)) :=
  matchesChecks_of_row_spec mul genL genR L.inverse R.inverse as bs decode (checkOrder basis rows addresses)
    (fun h => (!h, h)) (fun e => (K e).val) J _
    (emitZ_row_spec mul genL genR as bs L R decode hmul hL hR H J K basis rows addresses)

end Comparison

end QLDPCEncoding.OrderedNativeChecks
