import QLDPCEncoding.KernelDirectory
import QLDPCEncoding.RecursiveProgram

namespace QLDPCEncoding.FastLine
open TailProjection AdditiveFFT
variable {I X : Type} [Fintype I] [Fintype X]

def directoryRate (level m : ℕ) :=
  11^level*((20*kernelRate m+512)*(m+6))

theorem rate_step {level m v : ℕ} (hm : m ≤ v) :
    10*directoryRate level m + (20*kernelRate v+512)*(v+6) ≤ directoryRate (level+1) v := by
  have h : directoryRate level m ≤ directoryRate level v := by
    unfold directoryRate kernelRate forestRate treeRate
    gcongr
  have h' : (20*kernelRate v+512)*(v+6) ≤ directoryRate level v :=
    Nat.le_mul_of_pos_left _ (by positivity)
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ h) h').trans_eq
    (by unfold directoryRate; rw [pow_succ]; ring)

def Call.Directory (level : ℕ) : Call I X → Prop
  | .seed _ => True
  | .recurse run => ∀ ts y, run ts = some y →
      visits y ≤ directoryRate level (Nat.log 2 (Fintype.card X))*
        (1+Fintype.card (I × X)+slots y)

theorem kernel_amortized {K : Type} [Fintype K] [Nonempty X] [Nonempty I]
    {m v : ℕ} (he : Fintype.card K = 2^m) (hm : m ≤ v) (s : ℕ) :
    (20*kernelRate m+512)*(kernelBase (I × X) K m+s) ≤
      (20*kernelRate v+512)*(v+6)*(1+Fintype.card (I × (K × X))+s) := by
  rw [mul_assoc (20*kernelRate v+512)]
  apply Nat.mul_le_mul
  · unfold kernelRate forestRate treeRate
    gcongr
  let j := Fintype.card (I × X)
  have hj : 0 < j := Fintype.card_pos
  have h₁ : j ≤ j*2^m := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have h₂ : 2^m ≤ j*2^m := Nat.le_mul_of_pos_left _ hj
  have hn : Fintype.card (I × (K × X)) = j*2^m := by
    unfold j; rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,he];ring
  have hn' : Fintype.card ((I × X) × K) = j*2^m := by rw [Fintype.card_prod,he]
  rw [hn,kernelBase,hn',he,channels,Fintype.card_fin]
  have hh := Nat.mul_le_mul h₁ (Nat.succ_le_succ hm)
  change 1+j*(m+1)+2^m+j+2^m+j*2^m+s ≤ _
  have hh' : j*(m+1) ≤ j*2^m*(v+1) := hh
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hh' 1) _) _) _) _) _).trans
  rw [mul_add (j*2^m),mul_one,add_mul v 6,mul_add v,mul_add v,mul_comm v (j*2^m)]
  omega

end QLDPCEncoding.FastLine
