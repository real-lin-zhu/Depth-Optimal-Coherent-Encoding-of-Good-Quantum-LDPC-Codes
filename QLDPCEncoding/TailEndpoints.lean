import QLDPCEncoding.OrderedCoordinates
import QLDPCEncoding.TailQuery

namespace QLDPCEncoding.AdditiveFFT
open BitListing LabelQuery

variable {I X : Type} [DecidableEq I] {m : ℕ} (order : Fin m ≃ I)
    {E : Finset (Finset I)} (xs : VisitOrder E)
    {x : WireOrder X} (u : LabelQuery (padded (supportOrder order E)) x)

def paddedPass {o : VisitOrder E} (u : LabelQuery (padded o) x) (w : ℕ) (ls : List (List (CNOT X))) : Counted (Option (List ℕ)) := do
  let keys ← supportKeys order xs
  let data := u.records (paddedKey (WireOrder.raw xs inferInstance ((WireTag.masks order).restrict (fun s => s ∈ E))).code) (endpoints ls)
  let out := finish w (keys.map Nat.succ ++ [0]) data
  returnWithCost out (keys.length+1+data.length) w
where
  returnWithCost (out : Counted (Option (List ℕ))) (n w : ℕ) :=
    (⟨out.value,out.work+n*(2*w+2)⟩ : Counted _)

theorem paddedPass_spec (w : ℕ) (ls : List (List (CNOT X))) :
    let t := paddedPass order xs u w ls
    let g := 2*ls.flatten.length
    t.value = some (ls.flatten.flatMap fun r => [x.code r.control,x.code r.target]) ∧
    t.work ≤ labelPassCost m w (E.card+1) g + (E.card+1+g)*(2*w+2) := by
  let o := EvaluationLayers.support order E
  obtain ⟨hv,hw⟩ := u.finish_spec (paddedKey o.code) (endpoints ls) w
  have hl : (supportOrder order E).items.length = E.card :=
    o.length.trans (Fintype.card_coe _)
  have hz : (padded (supportOrder order E)).items.length = E.card+1 := by
    simp [padded,hl]
  rw [hz,endpoints_length,padded_keys] at hw
  rw [padded_keys] at hv
  obtain ⟨he,hb⟩ := supportKeys_spec order xs
  have hlen : o.scan.keys.length = E.card := o.scan_length.trans hl
  have hdata : (u.records (paddedKey o.code) (endpoints ls)).length = 2*ls.flatten.length := by
    rw [records,List.length_map,endpoints_length]
  have keyEq : (WireOrder.raw xs inferInstance ((WireTag.masks order).restrict (fun s => s ∈ E))).code = o.code := rfl
  simp only [paddedPass,keyEq,Counted.bind_value,Counted.bind_work,he,paddedPass.returnWithCost]
  constructor
  · rw [WireOrder.scan_keys]
    apply hv.trans
    simp only [endpoints,List.map_flatMap,List.map_cons,List.map_nil]
  · rw [show (EvaluationLayers.support order E).scan.keys.length = _ from hlen,
        WireOrder.scan_keys,hdata,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add
      (hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) hw) _

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.TailProjection
open AdditiveFFT BitListing
variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommGroup G] [Fintype G] [DecidableEq G]
  {E : Finset (Finset I)} (xs : VisitOrder E) (e : Finset I ≃ G)
  {m k : ℕ} (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
  (x : J → J → Bits (Finset I)) {d : ℕ} (hp : channels J I ≤ 2^d) (plan : TailPlan E k)

variable (ys : VisitOrder (dual E))

/-- Generate the two coordinate circuits and the middle circuit once. Use
the assembled layers both to size the endpoint pass and to recover layer boundaries. -/
def tailEndpoints (data : TailEvaluation.RankData I J) (width : ℕ → ℕ) : Option (TailImage (J × G) × Counted (Option (List ℕ))) :=
  match coordinatesAt E order xs plan, coordinatesAt (dual E) order ys plan.other with
  | some a, some c =>
    let b := middleBits E xs order jo data hp plan
    let j := (WireOrder.numbered jo).toVisitOrder
    let X := extractRows e E j xs (WireOrder.masks order).toVisitOrder a.2
    let Z := expandRows e E j c.2
    let ls := CleanAddition.composeLayers X (CleanAddition.composeLayers b Z)
    let bank := tailBank E xs jo order a.1 (middleBankAt E xs jo d plan) c.1
    pure (⟨bank,ls⟩,paddedPass order xs (tailQuery E jo order plan e xs d a.1 c.1)
      (width ls.flatten.length) ls)
  | _,_ => none

set_option maxHeartbeats 800000 in
theorem tailEndpoints_spec (width : ℕ → ℕ)
    (hx : xs = supportOrder order E) (hy : ys = supportOrder order (dual E)) {y : TailImage (J × G)}
    (h : tailLayers E e order jo x hp plan = some y) :
    let w := width y.2.flatten.length
    let o := endpointOrder jo order e y.1
    let g := 2*y.2.flatten.length
    ∃ t, tailEndpoints xs e order jo hp plan ys (TailEvaluation.rankData (cardOrder order) x) width = some (y,t) ∧
      t.value = some (y.2.flatten.flatMap fun r => [o.code r.control,o.code r.target]) ∧
      t.work ≤ labelPassCost m w (E.card+1) g + (E.card+1+g)*(2*w+2) := by
  subst xs ys
  unfold tailLayers at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold tailEndpoints
  rw [coordinatesAt_eq,coordinatesAt_eq,ha,hc]
  cases plan with
  | low h₁ h₂ =>
    simp only [middleBits,productFrom_eq]
    exact ⟨_,rfl,paddedPass_spec order (supportOrder order E)
      (tailQuery E jo order (.low h₁ h₂) e (supportOrder order E) d a.1 c.1) _ _⟩
  | high h₁ h₂ =>
    simp only [middleBits,highFrom_eq]
    exact ⟨_,rfl,paddedPass_spec order (supportOrder order E)
      (tailQuery E jo order (.high h₁ h₂) e (supportOrder order E) d a.1 c.1) _ _⟩

end QLDPCEncoding.TailProjection
