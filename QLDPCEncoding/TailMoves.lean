import QLDPCEncoding.RankMoves
import QLDPCEncoding.SliceMoves
import QLDPCEncoding.KernelTailPass

namespace QLDPCEncoding.TailProjection.StageMoves
open AdditiveFFT TailEvaluation DegreeCorrection FastLine
variable {I G J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [DecidableEq G] {m k d : ℕ}
    (E : Finset (Finset I)) (e : Finset I ≃ G) (order : Fin m ≃ I)
    (jo : Fin (Fintype.card J) ≃ J) (x : J → J → Bits (Finset I))
    (hp : channels J I ≤ 2^d) (plan : TailPlan E k)

set_option synthInstance.maxSize 8192

def center (data : RankData I J) : Counted (TailImage (J × E)) :=
  let o := supportOrder order E
  let v := cardOrder order
  match plan with
  | .low hc _ =>
    let z := product E hc v o jo data hp
    ⟨⟨Bank.ordered (rankOrder E o jo d),z.value⟩,z.work⟩
  | .high hc _ =>
    let z := upper E v o jo data hp hc
    ⟨⟨Bank.ordered (highOrder E o jo d),z.value⟩,z.work⟩

theorem center_spec :
    let z := center E order jo hp plan (rankData (cardOrder order) x)
    z.value = middleLayers E order jo x hp plan ∧ z.work ≤ 16*slots z.value.2 := by
  let o := supportOrder order E
  let v := cardOrder order
  let data := rankData v x
  cases plan with
  | low hc _ =>
    refine ⟨?_,product_work E hc v o jo data hp⟩
    exact congrArg (fun ls => (⟨Bank.ordered (rankOrder E o jo d),ls⟩ : TailImage (J × E)))
      (productFrom_eq E hc v o jo x hp)
  | high hc _ =>
    refine ⟨?_,upper_work E v o jo data hp hc⟩
    exact congrArg (fun ls => (⟨Bank.ordered (highOrder E o jo d),ls⟩ : TailImage (J × E)))
      (highFrom_eq E v o jo x hp hc)

def assemble (a : EvalTree.AdderImage E (Finset I)) (b : Counted (TailImage (J × E)))
    (c : EvalTree.AdderImage (dual E) (Finset I)) (ca cc : ℕ) : Counted (TailImage (J × G)) :=
  let o := (WireOrder.numbered jo).toVisitOrder
  let t := transpose (supportOrder order E) (WireOrder.masks order).toVisitOrder a.2
  let u := replicateOn o ((Equiv.refl J).prodCongr e) (Equiv.refl (J × E)) ⟨t.value,ca+t.work⟩
  let v := replicateOn o ((Equiv.refl J).prodCongr (flip E))
    ((Equiv.refl J).prodCongr (reverseIndex e)) ⟨c.2,cc⟩
  let z := compose u (compose ⟨b.value.2,b.work⟩ v)
  ⟨⟨tailBank E (supportOrder order E) jo order a.1 b.value.1 c.1,z.value⟩,z.work⟩

omit [DecidableEq G] in
theorem assemble_work (a : EvalTree.AdderImage E (Finset I)) (b : Counted (TailImage (J × E)))
    (c : EvalTree.AdderImage (dual E) (Finset I)) (ca cc : ℕ) (hj : 1 ≤ Fintype.card J)
    (hca : ca ≤ 20*slots a.2) (hcc : cc ≤ 20*slots c.2)
    (hm : b.work ≤ 16*slots b.value.2) :
    let y := assemble E e order jo a b c ca cc
    y.work ≤ (44+Fintype.card J)*slots y.value.2 := by
  let o := (WireOrder.numbered jo).toVisitOrder
  have hl : o.items.length = Fintype.card J := (WireOrder.numbered jo).length
  have ho : 1 ≤ o.items.length := hl.symm ▸ hj
  let t := transpose (supportOrder order E) (WireOrder.masks order).toVisitOrder a.2
  have ht : ca+t.work ≤ 30*slots t.value := by
    have h1 := transpose_work (supportOrder order E) (WireOrder.masks order).toVisitOrder a.2
    have h2 := transpose_slots (supportOrder order E) (WireOrder.masks order).toVisitOrder a.2
    unfold t
    omega
  have hu := repeat_work o ((Equiv.refl J).prodCongr e) (Equiv.refl (J × E))
    ⟨t.value,ca+t.work⟩ ho ht
  have hv := repeat_work o ((Equiv.refl J).prodCongr (flip E))
    ((Equiv.refl J).prodCongr (reverseIndex e)) ⟨c.2,cc⟩ (n := 30) ho (hcc.trans (Nat.mul_le_mul_right _ (by decide)))
  have hb := compose_work ⟨b.value.2,b.work⟩ _ (hm.trans (Nat.mul_le_mul_right _ (by omega))) hv
  have ha := compose_work _ _ (hu.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 4))) hb
  exact ha.trans (Nat.mul_le_mul_right _ (by omega))

/-- Assemble the two coordinate passes and rank stage. The multiplier
charges each reference transfer at the endpoint width plus a tag bit. -/
def emit (data : RankData I J) : Option (Counted (TailImage (J × G))) := do
  let a ← coordinateCost order E plan
  let c ← coordinateCost order (dual E) plan.other
  let z := assemble E e order jo a.value (center E order jo hp plan data)
    c.value a.work c.work
  pure ⟨z.value,z.work*(1+passWidth m z.value.2.flatten.length)⟩

theorem emit_spec (hj : 1 ≤ Fintype.card J) {y : TailImage (J × G)}
    (hy : tailLayers E e order jo x hp plan = some y) :
    ∃ cost, emit E e order jo hp plan (rankData (cardOrder order) x) = some ⟨y,cost⟩ ∧
      cost ≤ (44+Fintype.card J)*slots y.2*(1+passWidth m y.2.flatten.length) := by
  unfold tailLayers at hy
  obtain ⟨a,ha,hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨c,hc,hy⟩ := Option.bind_eq_some_iff.mp hy
  cases hy
  unfold emit
  obtain ⟨ca,ea,ba⟩ := coordinateCost_spec order E plan ha
  obtain ⟨cc,ec,bc⟩ := coordinateCost_spec order (dual E) plan.other hc
  rw [ea,ec]
  obtain ⟨hv,hw⟩ := center_spec E order jo x hp plan
  have hb := assemble_work E e order jo a
    (center E order jo hp plan (rankData (cardOrder order) x)) c ca cc hj ba bc hw
  generalize center E order jo hp plan (rankData (cardOrder order) x) = b at hv hb ⊢
  obtain ⟨b,t⟩ := b
  dsimp only at hv
  subst b
  exact ⟨_,rfl,Nat.mul_le_mul_right _ hb⟩

end QLDPCEncoding.TailProjection.StageMoves
