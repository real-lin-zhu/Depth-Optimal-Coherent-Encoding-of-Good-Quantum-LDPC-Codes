import QLDPCEncoding.PortProgram
import QLDPCEncoding.BranchWords

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine TailProjection AdditiveFFT InverseListing
open FastLine.NumericRows

variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] (rows : Fin r ≃ I) (xo : Fin q ≃ X)

local notation "G" => Binary T.size × X

theorem portBounds (m r q N records : ℕ) (hr : r ≤ m) (hq : q ≤ m)
    (hm : m ≤ Nat.log 2 N) :
    let w := routingWidth N records
    2 ≤ w ∧ m ≤ w+1 ∧ r*q ≤ w+1 ∧ r*q*2^m ≤ 2^(w+1) := by
  intro w
  have ha := Nat.mul_le_mul (hr.trans (hm.trans (Nat.le_succ _)))
    (hq.trans (hm.trans (Nat.le_succ _)))
  have hh : r*q+m+2 ≤ w := by
    simp only [w,routingWidth,Nat.succ_eq_add_one] at ha ⊢
    omega
  refine ⟨by omega,by omega,by omega,?_⟩
  apply le_trans (Nat.mul_le_mul_right (2^m) ((Nat.lt_two_pow_self (n := r*q)).le))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 750000 in
theorem portCharge [Nonempty I] [Nonempty X]
    (ar : letI := (binaryOps o edges T).group b; Arithmetic G)
    (N records : ℕ) (hr : r ≤ T.size) (hq : q ≤ T.size) (hm : T.size ≤ Nat.log 2 N)
    (ts : List (TranslationTerm I I G)) (l u : TailImage ((I × X) × Binary T.size)) (k : ℕ) :
    letI := (binaryOps o edges T).group b
    let w := routingWidth N records
    let a := Fintype.card (I × X)
    let d := a*2^T.size
    let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
    let v := kernelLabels jo (Equiv.refl _) (maskOrder T.size)
    let f := meteredLayout o edges T h b I ar
    let go := numericOrder (addressOrder T xo)
    let t := emitAssembly f jo (maskOrder T.size) go ts (endpointOrder T rows xo)
      (ofRows v l) (ofRows v u) k
    let s := translations ((kernelEnum jo (Equiv.refl _) (maskOrder T.size)).trans f) go ts
    let perm := portProgram o edges T b rows xo ar (w+1)
    (∀ j, extent d (t.1 j).value ≤ 2^w →
      Charged w d ar.limit perm (seed d s (ofRows v l) (ofRows v u) j k)
        (seedShifts w d s (ofRows v l) (ofRows v u) j k) (t.1 j)) ∧
    (∀ z : TailImage (I × X), let y := ofRows (numericOrder jo) z
      extent d (t.2 y).value ≤ 2^w →
      Charged w d ar.limit perm (recurse d s (ofRows v l) (ofRows v u)
        (lift a (2^T.size) y) k)
        (recursiveShifts w a (2^T.size) s (ofRows v l) (ofRows v u) y k) (t.2 y)) := by
  let _ := (binaryOps o edges T).group b
  intro w a d jo v f go t s perm
  have hc : Fintype.card (I × X) = r*q :=
    by simpa using Fintype.card_congr (portPairs rows xo)
  obtain ⟨hw,h₁,h₂,h₃⟩ := portBounds T.size r q N records hr hq hm
  rw [← hc] at h₂ h₃
  have hp := portProgram_spec o edges T h b rows xo ar (w+1) h₁ h₂ h₃
  rw [← meteredLayout_eq o edges T h b I ar] at hp
  have hv : v.items.length = d := (kernel_ordinals jo (Equiv.refl _) (maskOrder T.size)).length
  have hs : WellFormed d s := by
    unfold s
    rw [← sparse_spec]
    have hlen : (numericOrder (kernelEnum jo (Equiv.refl _) (maskOrder T.size))).items.length = d :=
      (Ordinals.numbered _).length
    rw [← hlen]
    exact WellFormed.ofRows _ _
  have hl := WellFormed.ofRows v l
  have hu := WellFormed.ofRows v u
  rw [hv] at hl hu
  obtain ⟨ha,hb⟩ := emitFrom_charged f jo (maskOrder T.size) (endpointOrder T rows xo)
    hw hp s _ _ k hs hl hu
  refine ⟨ha,?_⟩
  intro z y
  have hz := WellFormed.ofRows (numericOrder jo) z
  rw [show (numericOrder jo).items.length = a from (Ordinals.numbered jo).length] at hz
  exact hb y hz

end QLDPCEncoding.AddressOps.Edge
