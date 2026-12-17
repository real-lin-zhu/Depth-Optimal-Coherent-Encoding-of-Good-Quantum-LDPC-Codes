import QLDPCEncoding.EndpointCall

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine AdditiveFFT InverseListing
variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype I] [DecidableEq I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X) (k : ℕ) (hz : 2^(k+1) < T.size)
  {level index price : ℕ} {a : Call I X}

local notation "G" => Binary T.size × X


set_option maxHeartbeats 1100000 in
def checkedCompile (v : EndpointCall rows xo level a index price)
    (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (cap : ℕ)
    (hcap : letI := (binaryOps o edges T).group b; ar.limit = cap)
    (hprice : price ≤ cap) (pr : 0 < r) (hi : index ≤ q) (hs : q ≤ T.size) :
    EndpointCall rows (addressOrder T xo) (level+1)
      (.recurse (compile o edges T h b rows xo k hz a)) index cap where
  run := endpointCompile o edges T h b rows xo k hz v ar
  correct := by
    intro hri ts y hy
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
    have cost : bill ≤ stepCharge (2^T.size*q) ts.length cap := by
      unfold bill
      rw [← hcap]
      exact Nat.add_le_add ((Nat.add_le_add cw (backwardCharge_le tw)).trans (stepCharge_covers _ _ _))
        ((Nat.add_le_add_right pw _).trans (rankCharge_le rows xo (hri.trans (hi.trans hs)) hs pq))
    have ha : endpointProgram o edges T h b rows xo k hz ar ts = some ⟨t,bill⟩ := by
      unfold endpointProgram
      dsimp only
      rw [meteredLayout_eq,ce,te]
      unfold endpointKernel at ht
      dsimp only
      erw [pe,ht]
      rfl
    have hf : numericOrder (endpointOrder T rows xo) = callOrder rows go :=
      cast_numericOrder _ _
    have hq : 0 < q := Nat.zero_lt_of_lt (xo.symm (Classical.arbitrary X)).isLt
    have hx : q ≤ 2^T.size*q := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    have hm : T.size ≤ Nat.log 2 (2^T.size*q) :=
      Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_right _ hq)
    unfold endpointCompile
    rw [ha]
    cases a with
    | seed bound =>
      cases he
      obtain ⟨hy,hw⟩ := h₁ (Nat.log 2 bound)
      have hp := forwardCharge_le ar.limit hy hw
      rw [hf] at hy
      refine ⟨⟨_,_⟩,rfl,hy,?_⟩
      apply Nat.add_le_add _ (cost.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos level)))
      apply hp.trans
      apply Nat.mul_le_mul (Nat.add_le_add_right hcap.le _)
      exact ((Nat.mul_le_mul_left _ (passBudget_all hm le_rfl le_rfl)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos level)))
    | recurse run =>
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨z,hz',hv,hw⟩ := v.correct hri _ u hu
      obtain ⟨hy,hb⟩ := h₂ u
      have hi := kernel_included k hz (layout o edges T h b I) jo (maskOrder T.size)
        (numericOrder go) ts _ hr u
      have hj : numericOrder jo = callOrder rows xo := quotient_order _ _
      have hbill := forwardCharge_le ar.limit hy hb
      rw [hj] at hbill
      rw [hf,hj] at hy
      rw [hj] at hb
      refine ⟨⟨(t.recurse z.value).value,z.work+((forwardCharge ar.limit (t.recurse z.value)).work+t.supportWork)+bill⟩,?_,?_,?_⟩
      · dsimp only
        rw [hz']
        rfl
      · exact (congrArg (fun x => (t.recurse x).value) hv).trans hy
      · rw [hv]
        have hpre := Nat.mul_le_mul_left level (stepCharge_mono hx
          (AddressBlocks.down_length rows (Prod.snd : G → X) ts) hprice)
        have hstep := priced_step (level := level) hprice hx hm hi.1 hi.2
        change z.work + _ + bill ≤ _
        rw [hcap] at hbill ⊢
        rw [Nat.succ_mul level]
        omega

end QLDPCEncoding.AddressOps.Edge
