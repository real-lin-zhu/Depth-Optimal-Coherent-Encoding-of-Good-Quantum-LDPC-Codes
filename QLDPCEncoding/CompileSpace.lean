import QLDPCEncoding.KernelSpace
import QLDPCEncoding.CompileDirectory

namespace QLDPCEncoding.FastLine

def Call.Space {I X : Type} [Fintype X] : Call I X → Prop
  | .seed _ => True
  | .recurse run => ∀ ts y, run ts = some y →
      y.1.order.Fits (spaceFactor (Nat.log 2 (Fintype.card X)))

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine AdditiveFFT

variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype I] [DecidableEq I] [Nonempty I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X) (k : ℕ) (hz : 2^(k+1) < T.size)
  (a : Call I X)
local notation "K" => Binary T.size
local notation "G" => K × X

set_option maxHeartbeats 1000000 in
theorem compile_space
    (hgap : 256*Real.sqrt T.size*Nat.clog 2 (T.size+2) ≤ (2:ℝ)^(k+1))
    (ha : a.Space) :
    (Call.recurse (compile o edges T h b rows xo k hz a)).Space := by
  let _ := (binaryOps o edges T).group b
  intro ts y hy
  unfold compile at hy
  obtain ⟨result,hr,he⟩ := Option.bind_eq_some_iff.mp hy
  unfold program at hr
  dsimp only at hr
  rw [(InverseListing.prepare_spec _ _ _ _ _ _ _).1] at hr
  let go := addressOrder T xo
  let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
  have hv := kernel_space k hz hgap (layout o edges T h b I) jo (maskOrder T.size)
    (WireOrder.numbered go).toVisitOrder ts _ hr
  let v := Nat.log 2 (Fintype.card G)
  have hk : Fintype.card K = 2^T.size :=
    (Fintype.card_congr (maskOrder T.size).symm).trans (by simp)
  have hm : T.size ≤ v := Nat.le_log_of_pow_le (by decide) (by
    rw [Fintype.card_prod,hk]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hx : Fintype.card X ≤ Fintype.card G := by
    rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hw := hv v hm
  cases a with
  | seed bound =>
    cases he
    exact hw.1 _
  | recurse run =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
    have hu' := (show u.1.order.Fits (spaceFactor (Nat.log 2 (Fintype.card X))) from ha _ u hu)
    exact hw.2 u (hu'.mono (spaceFactor_mono (Nat.log_monotone (b := 2) hx)))

end QLDPCEncoding.AddressOps.Edge
