import QLDPCEncoding.AddressDifference
import QLDPCEncoding.BinaryLabels
import Mathlib.Data.Nat.Pairing

namespace QLDPCEncoding.BinaryAddress
open TailEvaluation AdditiveFFT

def pairBits (w a b : ℕ) : Counted (List Bool) :=
  let h := subtractBits (digits w a) (digits w b) false
  let z := if h.value.1 then LabelQuery.affine w a b b else
    let t := LabelQuery.affine w a a a
    let u := plus t.value (digits w b) false
    ⟨u.value,t.work+u.work+w⟩
  ⟨z.value,h.work+z.work+2*w⟩

theorem pairBits_spec (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    (pairBits w a b).value = digits w (Nat.pair a b) ∧
    (pairBits w a b).work ≤ 24*(1+w)^2 := by
  obtain ⟨hh,_,hw⟩ := zone_spec w a b ha hb
  simp only [pairBits,hh,hw,decide_eq_true_eq,Nat.pair]
  split
  · obtain ⟨he,hc⟩ := LabelQuery.affine_spec w a b b hb
    rw [he,add_comm a]
    exact ⟨rfl,by nlinarith⟩
  · obtain ⟨he,hc⟩ := LabelQuery.affine_spec w a a a ha
    obtain ⟨hv,hd⟩ := plus_spec w (a+a*a) b false
    simp only [Bool.toNat_false,add_zero] at hv
    dsimp only
    rw [he,hv,hd,add_comm a (a*a)]
    exact ⟨rfl,by nlinarith⟩

theorem pair_lt_pow {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    Nat.pair a b < 2^(w+w) := by
  rw [pow_add,Nat.pair]
  split
  · nlinarith [Nat.mul_le_mul hb hb]
  · nlinarith [Nat.mul_le_mul ha ha]

end QLDPCEncoding.BinaryAddress
