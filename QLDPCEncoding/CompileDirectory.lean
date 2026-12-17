import QLDPCEncoding.CallDirectory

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
theorem compile_directory {level : ℕ}
    (hgap : 256*Real.sqrt T.size*Nat.clog 2 (T.size+2) ≤ (2:ℝ)^(k+1))
    (ha : a.Directory level) :
    (Call.recurse (compile o edges T h b rows xo k hz a)).Directory (level+1) := by
  let _ := (binaryOps o edges T).group b
  intro ts y hy
  unfold compile at hy
  obtain ⟨result,hr,he⟩ := Option.bind_eq_some_iff.mp hy
  unfold program at hr
  dsimp only at hr
  rw [(InverseListing.prepare_spec _ _ _ _ _ _ _).1] at hr
  let go := addressOrder T xo
  let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
  have hv := kernel_visits k hz hgap (layout o edges T h b I) jo (maskOrder T.size)
    (WireOrder.numbered go).toVisitOrder ts _ hr
  let v := Nat.log 2 (Fintype.card G)
  have hk : Fintype.card K = 2^T.size :=
    (Fintype.card_congr (maskOrder T.size).symm).trans (by simp)
  have hm : T.size ≤ v := Nat.le_log_of_pow_le (by decide) (by
    rw [Fintype.card_prod,hk]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hx : Fintype.card X ≤ Fintype.card G := by
    rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hn : Fintype.card (I × X) ≤ Fintype.card (I × G) := by
    rw [Fintype.card_prod,Fintype.card_prod]; exact Nat.mul_le_mul_left _ hx
  have hf := rate_step (level := level) (Nat.log_monotone (b := 2) hx)
  cases a with
  | seed bound =>
    cases he
    exact ((hv.1 _).trans (kernel_amortized hk hm _)).trans
      (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hf))
  | recurse run =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
    have hs := kernel_slots k hz (layout o edges T h b I) jo (maskOrder T.size)
      (WireOrder.numbered go).toVisitOrder ts _ hr u
    have hu' := ha _ u hu
    have hb := hu'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left hn _) hs))
    apply (hv.2 u).trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left 10 hb) (kernel_amortized hk hm _)).trans
    rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ hf

end QLDPCEncoding.AddressOps.Edge
