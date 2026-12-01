import QLDPCEncoding.NativeCheckSpaces
import Mathlib.Data.List.Nodup

/-!
# Ordered support lists for the native checks

A row only needs the two local words and the corner address.
The emitter scans the local labels, then sends each nonzero tensor entry
through the corner map. Its group operations take packed addresses as inputs.
-/

namespace QLDPCEncoding.NativeCheckEmission

open QEC.Coding

variable {A B G : Type} {X : Type*}

def cornerAddress (mul : X → X → X) (genL : A → X) (genR : B → X)
    (flipL : A → A) (flipR : B → B) (l r : Bool) (p : Face A B X) :
    Face A B X :=
  let x := if l then mul (genL p.1) p.2.2 else p.2.2
  (if l then flipL p.1 else p.1, if r then flipR p.2.1 else p.2.1,
    if r then mul x (genR p.2.1) else x)

def support (mul : X → X → X) (genL : A → X) (genR : B → X)
    (flipL : A → A) (flipR : B → B) (as : List A) (bs : List B)
    (l r : Bool) (g : X) (u : Bits A) (v : Bits B) : List (Face A B X) :=
  ((as.filter (fun a => decide (u a ≠ 0))) ×ˢ (bs.filter (fun b => decide (v b ≠ 0)))).map
    (fun (a, b) => cornerAddress mul genL genR flipL flipR l r (a, b, g))

theorem length_support_le (mul : X → X → X) (genL : A → X) (genR : B → X)
    (flipL : A → A) (flipR : B → B) (as : List A) (bs : List B)
    (l r : Bool) (g : X) (u : Bits A) (v : Bits B) :
    (support mul genL genR flipL flipR as bs l r g u v).length ≤ as.length * bs.length := by
  rw [support, List.length_map, List.length_product]
  exact Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)

def decodeFace (decode : X → G) (p : Face A B X) : Face A B G :=
  (p.1, p.2.1, decode p.2.2)

section Comparison

variable [Group G] (L : PairedLabels A G) (R : PairedLabels B G)
variable (decode : X → G) (mul : X → X → X) (genL : A → X) (genR : B → X)
variable (hmul : ∀ x y, decode (mul x y) = decode x * decode y)
variable (hL : ∀ i, decode (genL i) = L.generator i)
variable (hR : ∀ j, decode (genR j) = R.generator j)

include hmul hL hR

theorem decode_cornerAddress (l r : Bool) (p : Face A B X) :
    decodeFace decode (cornerAddress mul genL genR L.inverse R.inverse l r p) =
      L.corner R l r (decodeFace decode p) := by
  cases l <;> cases r <;> simp [cornerAddress, decodeFace, PairedLabels.corner, hmul, hL, hR]

private theorem map_support (as : List A) (bs : List B) (l r : Bool)
    (g : X) (u : Bits A) (v : Bits B) :
    (support mul genL genR L.inverse R.inverse as bs l r g u v).map (decodeFace decode) =
      ((as.filter (fun a => decide (u a ≠ 0))) ×ˢ (bs.filter (fun b => decide (v b ≠ 0)))).map
        (fun (a, b) => L.corner R l r (a, b, decode g)) := by
  simp only [support, List.map_map]
  apply List.map_congr_left
  rintro ⟨a, b⟩ _
  exact decode_cornerAddress L R decode mul genL genR hmul hL hR l r (a, b, g)

theorem support_nodup (as : List A) (bs : List B) (ha : as.Nodup) (hb : bs.Nodup)
    (l r : Bool) (g : X) (u : Bits A) (v : Bits B) :
    (support mul genL genR L.inverse R.inverse as bs l r g u v).Nodup := by
  apply List.Nodup.of_map (decodeFace decode)
  rw [map_support L R decode mul genL genR hmul hL hR]
  apply List.Nodup.map _ ((ha.filter _).product (hb.filter _))
  intro x y he
  have hp := (L.corner_involutive R l r).injective he
  exact Prod.ext (congrArg (fun p : Face A B G => p.1) hp) (congrArg (fun p : Face A B G => p.2.1) hp)

variable [DecidableEq G]

theorem mem_support_iff (as : List A) (bs : List B)
    (ha : ∀ a, a ∈ as) (hb : ∀ b, b ∈ bs)
    (l r : Bool) (g : X) (u : Bits A) (v : Bits B) (p : Face A B G) :
    p ∈ (support mul genL genR L.inverse R.inverse as bs l r g u v).map (decodeFace decode) ↔
      cornerCheck L R l r (decode g) u v p ≠ 0 := by
  rw [map_support L R decode mul genL genR hmul hL hR]
  have hmem (a : A) (b : B) :
      (a, b) ∈ ((as.filter (fun a => decide (u a ≠ 0))) ×ˢ
        (bs.filter (fun b => decide (v b ≠ 0)))) ↔ u a ≠ 0 ∧ v b ≠ 0 := by
    simp [List.mem_product, ha a, hb b]
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hA, hB⟩ := (hmem a b).mp hm
    simp only [cornerCheck, (L.corner_involutive R l r) (a, b, decode g)]
    exact mul_ne_zero hA hB
  · intro h
    let q := L.corner R l r p
    have haddr : q.2.2 = decode g := by
      by_contra hn
      exact h (if_neg hn)
    have hnonzero : u q.1 * v q.2.1 ≠ 0 := by
      change (if q.2.2 = decode g then u q.1 * v q.2.1 else 0) ≠ 0 at h
      rw [if_pos haddr] at h
      exact h
    refine List.mem_map.mpr ⟨(q.1, q.2.1), (hmem _ _).mpr (mul_ne_zero_iff.mp hnonzero), ?_⟩
    rw [← haddr]
    exact L.corner_involutive R l r p

variable {C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype G]

theorem mem_nativeX_iff {F : Type} [Fintype F] (H : Matrix C A Bit) (J : Matrix D B Bit)
    (K : Module.Basis F Bit (LinearMap.ker J.mulVecLin))
    (as : List A) (bs : List B) (ha : ∀ a, a ∈ as) (hb : ∀ b, b ∈ bs)
    (h : Bool) (c : C) (f : F) (g : X) (p : Face A B G) :
    p ∈ (support mul genL genR L.inverse R.inverse as bs h h g (H c) (K f).val).map
      (decodeFace decode) ↔
      parityCheckRow (nativeXChecks L R H J K) (h, c, f, decode g) p ≠ 0 := by
  rw [nativeXChecks_row]
  exact mem_support_iff L R decode mul genL genR hmul hL hR as bs ha hb h h g (H c) (K f).val p

theorem mem_nativeZ_iff {E : Type} [Fintype E] (H : Matrix C A Bit) (J : Matrix D B Bit)
    (K : Module.Basis E Bit (LinearMap.ker H.mulVecLin))
    (as : List A) (bs : List B) (ha : ∀ a, a ∈ as) (hb : ∀ b, b ∈ bs)
    (h : Bool) (e : E) (d : D) (g : X) (p : Face A B G) :
    p ∈ (support mul genL genR L.inverse R.inverse as bs (!h) h g (K e).val (J d)).map
      (decodeFace decode) ↔
      parityCheckRow (nativeZChecks L R H J K) (h, e, d, decode g) p ≠ 0 := by
  rw [nativeZChecks_row]
  exact mem_support_iff L R decode mul genL genR hmul hL hR as bs ha hb (!h) h g (K e).val (J d) p

end Comparison

end QLDPCEncoding.NativeCheckEmission
