import QLDPCEncoding.BranchTrace
import QLDPCEncoding.EndpointRecipe

namespace QLDPCEncoding.FastLine

def EndpointCall.Traces {I X : Type} [DecidableEq I] [DecidableEq X]
    {r q level index price : ℕ} {rows : Fin r ≃ I} {xo : Fin q ≃ X} {a : Call I X}
    (v : EndpointCall rows xo level a index price) : Prop :=
  (∀ j, a = .seed j → level = 0) ∧
  ∀ N records, q ≤ N → r ≤ index → ∀ ts y, a.layers ts = some y →
    ∀ z, v.run ts = some z → NumericRows.Traced (routingWidth N records) level (r*q) z

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine AdditiveFFT InverseListing
variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype I] [DecidableEq I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X) (k : ℕ) (hz : 2^(k+1) < T.size)
  {level index price : ℕ} {a : Call I X}

local notation "G" => Binary T.size × X


set_option maxHeartbeats 1800000 in
theorem checkedTrace [Nonempty I] (v : EndpointCall rows xo level a index price)
    (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (cap : ℕ)
    (hcap : letI := (binaryOps o edges T).group b; ar.limit = cap)
    (hprice : price ≤ cap) (pr : 0 < r) (hi : index ≤ q) (hs : q ≤ T.size)
    (hg : 256*Real.sqrt T.size*Nat.clog 2 (T.size+2) ≤ (2:ℝ)^(k+1)) (prev : v.Traces) :
    (checkedCompile o edges T h b rows xo k hz v ar cap hcap hprice pr hi hs).Traces := by
    refine ⟨(by intro j hj; cases hj),?_⟩
    intro N records hN hri ts y hy z hzrun
    change endpointCompile o edges T h b rows xo k hz v ar ts = some z at hzrun
    let _ := (binaryOps o edges T).group b
    change compile o edges T h b rows xo k hz a ts = some y at hy
    unfold compile at hy
    obtain ⟨result,hr,he⟩ := Option.bind_eq_some_iff.mp hy
    unfold program at hr
    dsimp only at hr
    rw [(prepare_spec _ _ _ _ _ _ _).1] at hr
    let go := addressOrder T xo
    let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
    obtain ⟨t,ht,h₁,h₂⟩ := endpointKernel_spec k hz (layout o edges T h b I) jo
      (maskOrder T.size) (numericOrder go) ts _ (endpointOrder T rows xo) hr
    let c := coefficientScan o edges T b rows xo ar ts
    have pq : 0 < q := Nat.zero_lt_of_lt (xo.symm (Classical.arbitrary X)).isLt
    obtain ⟨ce,cw⟩ := coefficientScan_spec o edges T h b rows xo ar ts pr pq
      (hri.trans (hi.trans hs)) hs
    let enum := TailProjection.kernelEnum jo (Equiv.refl _) (maskOrder T.size)
    let tr := NumericRows.scanTranslations ar (enum.trans (layout o edges T h b I))
      (numericOrder go) ts
    obtain ⟨te,tw⟩ := NumericRows.scanTranslations_spec ar
      (enum.trans (layout o edges T h b I)) (numericOrder go) ts
    rw [show (numericOrder go).items.length = 2^T.size*q from (Ordinals.numbered go).length] at tw
    let mat := grouped jo (layout o edges T h b I) (maskOrder T.size)
      (finProdFinEquiv.symm.trans (rows.prodCongr go)) rows
      (columns (finProdFinEquiv.symm.trans (rows.prodCongr go)) rows ts (periods r q)).value
    let pool := TailEvaluation.rankPool (cardOrder (Equiv.refl _)) jo mat
    obtain ⟨pe,pw⟩ := TailEvaluation.rankPool_spec (cardOrder (Equiv.refl _)) jo mat
    let bill := c.work+(tr.work+backwardCharge (2^T.size*q) ts.length ar.limit)+(pool.work+middleCharge T.size (Fintype.card (I × X)))
    have ha : endpointProgram o edges T h b rows xo k hz ar ts = some ⟨t,bill⟩ := by
      unfold endpointProgram
      dsimp only
      rw [meteredLayout_eq,ce,te]
      unfold endpointKernel at ht
      dsimp only
      erw [pe,ht]
      rfl
    have hc : r*q = Fintype.card (I × X) := by
      simpa using (Fintype.card_congr (portPairs rows xo)).symm
    have hdim : 2 ≤ T.size := by have := Nat.one_le_two_pow (n := k+1); omega
    have hlow : 1 ≤ Fintype.card (I × X) := by rw [← hc]; exact Nat.mul_pos pr pq
    have hupp : Fintype.card (I × X) ≤ T.size^2 := by
      rw [← hc,pow_two]
      exact Nat.mul_le_mul (hri.trans (hi.trans hs)) hs
    have prep : NumericRows.PoolBudget jo mat (c.work+pool.work) :=
      NumericRows.poolBudget_spec jo mat (finProdFinEquiv.symm.trans (rows.prodCongr go))
        rows ar (placed o.unit ar) ts q (columnWidth r q T.size) ce
    obtain ⟨l,u,hl,hu,sp⟩ := endpointAssembly k hz (layout o edges T h b I) jo
      (maskOrder T.size) (numericOrder go) ts _ (endpointOrder T rows xo) hdim hg hlow hupp prep hr ht
    have hm : T.size ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_right _ pq).trans hN)
    obtain ⟨cs,cr⟩ := portCharge o edges T h b rows xo ar N records
      (hri.trans (hi.trans hs)) hs hm ts l u k
    rw [meteredLayout_eq] at cs cr
    rw [show r*(2^T.size*q) = Fintype.card (I × X)*2^T.size by rw [← hc]; ring]
    let w := routingWidth N records
    have hw := (portBounds T.size r q N records (hri.trans (hi.trans hs)) hs hm).2.2.2
    have tb := NumericRows.translationBudget ar (enum.trans (meteredLayout o edges T h b I ar))
      (numericOrder go) ts w (backwardPort o edges T b rows xo ar (w+1)) (2*ar.limit)
      (backwardPort_spec o edges T h b rows xo ar (w+1) hw)
    rw [meteredLayout_eq,show (numericOrder go).items.length = 2^T.size*q from
      (Ordinals.numbered go).length,← mul_assoc 2 2 ar.limit] at tb
    let rest := tr.work+backwardCharge (2^T.size*q) ts.length ar.limit
    have tb' := tb.increase (e' := rest) (by
      unfold rest backwardCharge tr
      change _ + ts.length * (2^T.size*q*(4*ar.limit)) ≤ _
      omega)
    have hb : t.supportWork + bill =
        t.supportWork + middleCharge T.size (Fintype.card (I × X)) + (c.work+pool.work) + rest := by
      unfold rest bill
      omega
    unfold endpointCompile at hzrun
    rw [ha] at hzrun
    cases a with
    | seed bound =>
      have hlv := prev.1 bound rfl
      cases hzrun
      rw [hlv]
      dsimp only
      rw [hl,add_assoc,hb]
      exact NumericRows.traceSeed (cs (Nat.log 2 bound)) sp tb'
    | recurse run =>
      obtain ⟨b',hb',rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨p,hp,hv,_⟩ := v.correct hri _ b' hb'
      have ht' := prev.2 N records
        ((Nat.le_mul_of_pos_left _ Nat.one_le_two_pow).trans hN) hri _ b' hb' p hp
      have hj : numericOrder jo = callOrder rows xo := quotient_order _ _
      rw [hc] at ht'
      rw [← hj] at hv
      dsimp only at hzrun
      rw [hp] at hzrun
      cases hzrun
      dsimp only
      rw [hu,add_assoc p.work,add_assoc _ t.supportWork bill,hb]
      have cc := cr b'
      rw [← hv] at cc
      exact NumericRows.traceStep ht'
        (NumericRows.childExtent k (layout o edges T h b I) jo (maskOrder T.size)
          (numericOrder go) ts (endpointOrder T rows xo) _ _ _) cc sp tb'

end QLDPCEncoding.AddressOps.Edge
