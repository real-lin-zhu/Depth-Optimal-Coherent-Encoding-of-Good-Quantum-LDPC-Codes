import QLDPCEncoding.CoefficientScan
import QLDPCEncoding.GroupDigits

namespace QLDPCEncoding.AddressLevel
open BinaryAddress OrderedTranslationTerms AddressOps.Edge
variable {I C : Type} {B : AddressLevel I} {h a c : ℕ}
attribute [local instance] AddressLevel.eqX

def scanCost (h w n : ℕ) := n*((2*h+1)*(w+3)^2)

structure GroupEnumeration (B : AddressLevel I) (h : ℕ) extends GroupDigits B h where
  scan : Counted (List B.X)
  scan_eq : scan.value = enumerate B.order
  scan_le : ∀ w, B.n ≤ 2^w → scan.work ≤ scanCost h w B.n

namespace GroupEnumeration

def paired (G : GroupEnumeration B h) (k m : ℕ) : GroupEnumeration (B.paired k m) h :=
  ⟨G.toGroupDigits.paired k m,G.scan,G.scan_eq,G.scan_le⟩

theorem enough (B : AddressLevel I) : 0 < B.n :=
  Nat.zero_lt_of_lt (B.order.symm B.ops.unit).isLt

theorem scanStep (d n w : ℕ) (hn : 0 < n) (hw : 2^d*n ≤ 2^w) :
    scanCost h w n + 2^d*(d+3)^2 + 2^d*n*(d+3) ≤ scanCost (h+1) w (2^d*n) := by
  have hd : d ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ hn).trans hw)
  have hn' : n ≤ 2^d*n := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have hd' : 2^d ≤ 2^d*n := Nat.le_mul_of_pos_right _ hn
  have ht : d+3 ≤ (w+3)^2 := by nlinarith
  calc
    _ ≤ scanCost h w (2^d*n) + 2^d*n*(w+3)^2 + 2^d*n*(w+3)^2 := by
      unfold scanCost
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hn')
        (Nat.mul_le_mul hd' (Nat.pow_le_pow_left (by omega) _))) (Nat.mul_le_mul_left _ ht)
    _ = _ := by unfold scanCost; ring

def extend (G : GroupEnumeration B h) (u : Fin a ≃ I) (v : Fin c ≃ C)
    (P : Matrix C I Bit) : GroupEnumeration (B.extend u v P) (h+1) :=
  let T := basis B.ops (B.edgeIndices u) (B.checkIndices v) B.label P
  let z := coefficientScan T.size
  { toGroupDigits := G.toGroupDigits.extend u v P
    scan := ⟨z.value ×ˢ G.scan.value,G.scan.work+z.work+2^T.size*B.n*(T.size+3)⟩
    scan_eq := by
      dsimp only
      rw [G.scan_eq,(coefficientScan_spec T.size).1]
      exact (enumerate_prod _ _).symm
    scan_le := by
      intro w hw
      change 2^T.size*B.n ≤ 2^w at hw
      have hn := (Nat.le_mul_of_pos_left B.n (Nat.one_le_two_pow (n := T.size))).trans hw
      exact (Nat.add_le_add_right (Nat.add_le_add (G.scan_le w hn)
        (coefficientScan_spec T.size).2) _).trans (scanStep _ _ _ (enough B) hw) }

end GroupEnumeration
end QLDPCEncoding.AddressLevel
