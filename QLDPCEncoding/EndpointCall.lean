import QLDPCEncoding.TranslationRows
import QLDPCEncoding.SliceCharge
import QLDPCEncoding.TransformCharge
import QLDPCEncoding.ColumnCharge
import QLDPCEncoding.LayoutBudget
import QLDPCEncoding.RecursiveProgram

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection

variable {I X : Type} [DecidableEq I] [DecidableEq X] {r q : ℕ}
    (rows : Fin r ≃ I) (xo : Fin q ≃ X)

def callOrder := numericOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))

def siteCharge (m a : ℕ) :=
  2*TailEvaluation.sitesBudget (2^m) (a*(m+1)) (Nat.clog 2 (a*(m+1)))

/-- Each branch assembles one site circuit for each mask in its own
support. The second support may be the complementary image of a cutoff. -/
theorem siteCharge_covers {m : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (E F : Finset (Finset (Fin m))) (u : VisitOrder E) (v : VisitOrder F)
    (jo : Fin (Fintype.card J) ≃ J)
    (M : E → Matrix (J × TailEvaluation.Rank (Fin m)) (J × TailEvaluation.Rank (Fin m)) Bit)
    (N : F → Matrix (J × TailEvaluation.Rank (Fin m)) (J × TailEvaluation.Rank (Fin m)) Bit)
    (hp : Fintype.card (J × TailEvaluation.Rank (Fin m)) ≤
      2^Nat.clog 2 (Fintype.card J*(m+1))) :
    (TailEvaluation.cachedSites E u (channelOrder jo (Fin m)) M hp).work +
    (TailEvaluation.cachedSites F v (channelOrder jo (Fin m)) N hp).work ≤
      siteCharge m (Fintype.card J) := by
  have he : E.card ≤ 2^m := by simpa using Finset.card_le_univ E
  have hf : F.card ≤ 2^m := by simpa using Finset.card_le_univ F
  have hc : Fintype.card (J × TailEvaluation.Rank (Fin m)) = Fintype.card J*(m+1) := by
    rw [channelCard,channels,Fintype.card_fin]
  unfold siteCharge
  rw [two_mul]
  apply Nat.add_le_add
  · apply (TailEvaluation.cachedSites_work E u _ M hp).trans
    rw [hc]
    exact TailEvaluation.sitesBudget_mono he _ _
  · apply (TailEvaluation.cachedSites_work F v _ N hp).trans
    rw [hc]
    exact TailEvaluation.sitesBudget_mono hf _ _

/-- Each of the two tail calls uses a low plan and its high dual, so
there are two possible fast evaluation forests in total. -/
def middleCharge (m a : ℕ) :=
  siteCharge m a + TailEvaluation.channelCharge m (a*(m+1)) + 2*sliceCharge m + transformCharge m

def rankCharge (q : ℕ) := q*(1+Nat.log 2 q)^96*201306

theorem rankCharge_le {r q m : ℕ} {I X : Type} [Fintype I] [Fintype X]
    (rows : Fin r ≃ I) (xo : Fin q ≃ X) (hr : r ≤ m) (hq : q ≤ m) (pq : 0 < q) :
    TailEvaluation.rankBudget (Fintype.card (Fin m)) (channels (I × X) (Fin m)) +
      middleCharge m (Fintype.card (I × X)) ≤
      rankCharge (2^m*q) := by
  have hj : Fintype.card (I × X) = r*q :=
    (Fintype.card_congr (finProdFinEquiv.symm.trans (rows.prodCongr xo)).symm).trans
      (Fintype.card_fin _)
  have hm : m ≤ Nat.log 2 (2^m*q) :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_right _ pq)
  have ht : r*q*(m+1) ≤ (1+m)^3 := by
    rw [pow_succ,pow_two,add_comm m]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hr.trans (Nat.le_add_left _ _))
      (hq.trans (Nat.le_add_left _ _)))
  unfold TailEvaluation.rankBudget channels rankCharge middleCharge siteCharge sliceCharge transformCharge
  rw [hj,Fintype.card_fin]
  calc
    _ ≤ (1+m)^3*(1+m)^3*(2^m*(50*(1+m)^2))+
        (2*(2^m*(100000*(1+m)^8))+2^m*(1+m)^12*206+2*(25*2^m*m^96)+2^m*(1+m)^4*1000) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht ht))
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (TailEvaluation.sitesBudget_le m _ ht))
          (TailEvaluation.channelCharge_le ht)) le_rfl) le_rfl)
    _ = 2^m*(1+m)^8*200050+2^m*(1+m)^12*206+2^m*m^96*50+2^m*(1+m)^4*1000 := by ring
    _ ≤ 2^m*(1+m)^96*200050+2^m*(1+m)^96*206+2^m*(1+m)^96*50+2^m*(1+m)^96*1000 := by
      have hu : 1 ≤ 1+m := by omega
      gcongr
      all_goals omega
    _ = 2^m*(1+m)^96*201306 := by ring
    _ ≤ _ := by
      have he := Nat.le_mul_of_pos_right (2^m) pq
      gcongr

def stepCharge (q len price : ℕ) := 2*columnCharge q len price + rankCharge q

theorem stepCharge_le (q len price : ℕ) :
    stepCharge q len price ≤ 204*columnCharge q len price*(1+Nat.log 2 q)^91 := by
  let u := 1+Nat.log 2 q
  have hu : 1 ≤ u^91 := Nat.one_le_pow _ _ (Nat.le_add_right _ _)
  have hr : rankCharge q ≤ 202*(columnCharge q len price*u^91) := by
    change q*u^96*201306 ≤ _
    apply le_trans (b := 202*(q*u^5*1000*u^91))
    · ring_nf
      omega
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  have h := Nat.le_mul_of_pos_right (columnCharge q len price) hu
  unfold stepCharge
  rw [mul_assoc]
  change _ ≤ 204*(columnCharge q len price*u^91)
  omega

theorem stepCharge_mono {q n l s p b : ℕ} (hq : q ≤ n) (hl : l ≤ s) (hp : p ≤ b) :
    stepCharge q l p ≤ stepCharge n s b :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (columnCharge_mono hq hl hp)) (by
    unfold rankCharge
    have := Nat.log_monotone (b := 2) hq
    gcongr)

theorem stepCharge_covers (q len price : ℕ) :
    columnCharge q len price + len*(q*(5*price+4)) ≤ 2*columnCharge q len price := by
  rw [two_mul]
  apply Nat.add_le_add_left
  unfold columnCharge
  rw [mul_left_comm len]
  apply Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity))
  have h : 5*price+4 ≤ 4*(32*(3*Nat.log 2 q+1+1)^2+2*price+5) := by omega
  have he := Nat.mul_le_mul_left len h
  rw [mul_left_comm len] at he
  omega

def callBudget (level q g d : ℕ) := level*(3*passBudget (Nat.log 2 q) g d)

theorem callBudget_step {level q n m g l g' l' : ℕ} (hq : q ≤ n) (hm : m ≤ Nat.log 2 n)
    (hg : g ≤ g') (hl : l ≤ l') :
    callBudget level q g l + 3*passBudget m g' l' ≤ callBudget (level+1) n g' l' := by
  unfold callBudget
  rw [Nat.succ_mul level]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (passBudget_all (Nat.log_monotone hq) hg hl)))
    (Nat.mul_le_mul_left _ (passBudget_all hm le_rfl le_rfl))

theorem priced_step {level q n m g l g' l' p b : ℕ} (hp : p ≤ b)
    (hq : q ≤ n) (hm : m ≤ Nat.log 2 n) (hg : g ≤ g') (hl : l ≤ l') :
    (p+1)*callBudget level q g l + (b+1)*(3*passBudget m g' l') ≤
    (b+1)*callBudget (level+1) n g' l' := by
  apply le_trans _ (Nat.mul_le_mul_left (b+1) (callBudget_step hq hm hg hl))
  rw [mul_add]
  gcongr

def Call.layers : Call I X → Generator I X
  | .seed _ => fun _ => none
  | .recurse run => run

/-- A program on the very same projected terms as the symbolic call.
The counter accumulates support work and numeric record visits at every recursion level. -/
structure EndpointCall (level : ℕ) (a : Call I X) (index price : ℕ) where
  run : Terms I X → Option (Counted NumericRows)
  correct : r ≤ index → ∀ ts y, a.layers ts = some y →
    ∃ z, run ts = some z ∧ z.value = NumericRows.ofRows (callOrder rows xo) y ∧
      z.work ≤ (price+1)*callBudget level q y.2.flatten.length y.2.length + level*stepCharge q ts.length price

theorem cast_numericOrder {Y : Type} {n m : ℕ} (h : n = m) (e : Fin m ≃ Y) :
    numericOrder ((finCongr h).trans e) = numericOrder e := by
  subst n
  rfl

variable [Fintype I] [Fintype X]

omit [DecidableEq I] [DecidableEq X] in
theorem quotient_order :
    numericOrder (cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))) =
    callOrder rows xo := cast_numericOrder _ _

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.AddressOps.Edge
open BinaryKernelElimination FastLine AdditiveFFT InverseListing
variable {X A I : Type} {n r q : ℕ} (o : AddressOps X) (edges : Fin n ≃ A × X)
  (T : State n) (h : o.Lawful) (b : (binaryOps o edges T).Lawful)
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype I] [DecidableEq I]
  (rows : Fin r ≃ I) (xo : Fin q ≃ X) (k : ℕ) (hz : 2^(k+1) < T.size)
  {level index price : ℕ} {a : Call I X} (v : EndpointCall rows xo level a index price)

local notation "G" => Binary T.size × X

def endpointOrder : Fin (Fintype.card (I × X)*2^T.size) ≃ I × G :=
  let go := addressOrder T xo
  let f := finProdFinEquiv.symm.trans (rows.prodCongr go)
  (finCongr (by
    have he : Fintype.card (I × X) = r*q :=
      (Fintype.card_congr (finProdFinEquiv.symm.trans (rows.prodCongr xo)).symm).trans
        (Fintype.card_fin _)
    rw [he];ring)).trans f

def endpointProgram (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (ts : Terms I G) : Option (Counted EndpointKernel) :=
  letI := (binaryOps o edges T).group b
  let f := meteredLayout o edges T h b I ar
  let go := addressOrder T xo
  let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr xo))
  let c := coefficientScan o edges T b rows xo ar ts
  let enum := TailProjection.kernelEnum jo (Equiv.refl _) (maskOrder T.size)
  let a := NumericRows.scanTranslations ar (enum.trans f) (numericOrder go) ts
  match c.value with
  | none => none
  | some x =>
    let pool := TailEvaluation.rankPool (cardOrder (Equiv.refl _)) jo x
    (endpointFrom k hz f jo (maskOrder T.size) (endpointOrder T rows xo) pool.value a.value).map
      fun t => (⟨t,c.work+(a.work+backwardCharge (2^T.size*q) ts.length ar.limit)+(pool.work+middleCharge T.size (Fintype.card (I × X)))⟩ : Counted _)

def endpointCompile (ar : letI := (binaryOps o edges T).group b; Arithmetic G) (ts : Terms I G) : Option (Counted NumericRows) :=
  letI := (binaryOps o edges T).group b
  do
  let z : Counted EndpointKernel ← endpointProgram o edges T h b rows xo k hz ar ts
  let t := z.value
  match a with
  | .seed j =>
    let y := forwardCharge ar.limit (t.seed (Nat.log 2 j))
    return ⟨y.value,y.work+t.supportWork+z.work⟩
  | .recurse _ =>
    let u ← v.run (AddressBlocks.down rows Prod.snd ts)
    let y := forwardCharge ar.limit (t.recurse u.value)
    return ⟨y.value,u.work+(y.work+t.supportWork)+z.work⟩

end QLDPCEncoding.AddressOps.Edge
