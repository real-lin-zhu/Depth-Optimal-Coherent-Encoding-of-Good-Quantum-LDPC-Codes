import QLDPCEncoding.AddressDifference
import QLDPCEncoding.NumericWidth
import QLDPCEncoding.BinaryLabels

namespace QLDPCEncoding.FastLine.NumericRows
open BinaryAddress TailEvaluation AdditiveFFT

/-- A piecewise translation of the input, output and scratch intervals.
A missing output offset means that the output is moved to the input. -/
structure Shift where
  left : ℕ
  right : Option ℕ
  scratch : ℕ

namespace Shift

def apply (a : Shift) (n i : ℕ) :=
  if i < n then a.left+i
  else if i < 2*n then (a.right.map (· + i)).getD (i-n)
  else a.scratch+i

def run (a : Shift) (w n : ℕ) (x : List Bool) : Counted (List Bool) :=
  let u := subtractBits x (digits w n) false
  let v := subtractBits x (digits w (2*n)) false
  let add := fun b => BinaryAddress.plus (digits w b) x false
  let t := if u.value.1 then add a.left
    else if v.value.1 then (a.right.map add).getD (pure u.value.2)
    else add a.scratch
  ⟨t.value,u.work+v.work+t.work+3*w+3⟩

theorem run_spec (a : Shift) (w n i : ℕ) (hn : 2*n < 2^w) (hi : i < 2^w) :
    let z := a.run w n (digits w i)
    z.value = digits w (a.apply n i) ∧ z.work ≤ 32*(w+1) := by
  obtain ⟨hu,hx,ha⟩ := zone_spec w i n hi (by omega)
  obtain ⟨hv,_,hb⟩ := zone_spec w i (2*n) hi hn
  have hp (b : ℕ) :
      (BinaryAddress.plus (digits w b) (digits w i) false).value = digits w (b+i) ∧
      (BinaryAddress.plus (digits w b) (digits w i) false).work = 8*w+1 := by
    simpa using BinaryAddress.plus_spec w b i false
  simp only [run,apply,hu,hv,ha,hb,decide_eq_true_eq]
  split
  · simp only [(hp _).1,(hp _).2,true_and]; omega
  · rename_i h
    split
    · cases he : a.right with
      | none =>
        simp only [Option.map_none,Option.getD_none,Counted.pure_value,Counted.pure_work,
          hx (by omega),true_and]
        omega
      | some b =>
        simp only [Option.map_some,Option.getD_some,(hp _).1,(hp _).2,true_and]
        omega
    · simp only [(hp _).1,(hp _).2,true_and]; omega

def sumRight (s : ℕ) : Shift := ⟨0,some 0,s⟩
def down (n : ℕ) : Shift := ⟨0,some n,n⟩
def up (n s : ℕ) : Shift := ⟨2*n,some 0,n+s⟩
def exchange (n : ℕ) : Shift := ⟨n,none,0⟩
def inside (n : ℕ) : Shift := ⟨2*n,some (2*n),2*n⟩

theorem formulas (n s : ℕ) :
    (sumRight s).apply n = (fun i => if i < 2*n then i else s+i) ∧
    (down n).apply n = first n ∧
    (up n s).apply n = next n s ∧
    (exchange n).apply n = swap n ∧
    (inside n).apply n = (fun i => n+(n+i)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext i <;>
    simp [apply,sumRight,down,up,exchange,inside,first,next,swap] <;> (try split_ifs) <;> omega

end Shift

def liftBits (w n q s k : ℕ) (x : List Bool) : Counted (List Bool) :=
  let u := subtractBits x (digits w (2*n)) false
  let a := if u.value.1 then BinaryAddress.combine w (digits w q) x (digits w k)
    else BinaryAddress.combine w (digits w s) (digits w k) u.value.2
  let b := if u.value.1 then pure a.value
    else BinaryAddress.plus (digits w (2*(n*q))) a.value false
  ⟨b.value,u.work+a.work+b.work+6*w+2⟩

theorem liftBits_spec (w n q s k i : ℕ) (hn : 2*n < 2^w) (hi : i < 2^w) (hk : k < 2^w) :
    let z := liftBits w n q s k (digits w i)
    z.value = digits w (liftIndex n q s k i) ∧ z.work ≤ 40*(1+w)^2 := by
  obtain ⟨hu,hx,ha⟩ := zone_spec w i (2*n) hi hn
  simp only [liftBits,liftIndex,hu,ha,decide_eq_true_eq]
  split
  · obtain ⟨he,hw⟩ := LabelQuery.affine_spec w k q i hi
    simp only [LabelQuery.affine] at he hw
    simp only [Counted.pure_value,Counted.pure_work,he,true_and]
    nlinarith
  · rename_i h
    obtain ⟨he,hw⟩ := LabelQuery.affine_spec w (i-2*n) s k hk
    simp only [LabelQuery.affine] at he hw
    obtain ⟨hb,hc⟩ := BinaryAddress.plus_spec w (2*(n*q)) (i-2*n+s*k) false
    simp only [hx (by omega),he,hb,hc,Bool.toNat_false,add_zero,true_and]
    nlinarith

end QLDPCEncoding.FastLine.NumericRows
