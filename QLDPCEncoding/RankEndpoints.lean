import QLDPCEncoding.RankQuery

namespace QLDPCEncoding.AdditiveFFT
open BitListing

def endpoints {X : Type} (ls : List (List (CNOT X))) :=
  ls.flatten.flatMap (fun g => [g.control,g.target])

theorem endpoints_length {X : Type} (ls : List (List (CNOT X))) :
    (endpoints ls).length = 2*ls.flatten.length := by
  unfold endpoints
  induction ls.flatten with
  | nil => rfl
  | cons g l ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil]
    omega

def labelPassCost (m w s a : ℕ) :=
  s*((5*m+1)*(m+1)) + (labelBudget w s a + a*(10*(1+w)^2))

theorem labelPassCost_le {m w s a : ℕ} (hm : m ≤ w) (ha : Nat.clog 2 (a+s) ≤ w) :
    labelPassCost m w s a ≤ (a+s)*(30*(w+1)^2) := by
  unfold labelPassCost labelBudget fetchBudget
  have hs : s ≤ a+s := Nat.le_add_left _ _
  have h : a ≤ a+s := Nat.le_add_right _ _
  calc
    _ ≤ (a+s)*((5*w+1)*(w+1)) +
      ((s+a)*(4*w+4)+(a+s)*((10*w+10)*(w+1))+(a+s)*(10*(1+w)^2)) := by gcongr
    _ ≤ _ := by ring_nf; omega

variable {I X : Type} [DecidableEq I] {m : ℕ} (order : Fin m ≃ I)
    {E : Finset (Finset I)} (xs : VisitOrder E)
    {x : WireOrder X} (u : LabelQuery (supportOrder order E) x)

def labelPass (w : ℕ) (ls : List (List (CNOT X))) : Counted (Option (List ℕ)) := do
  let keys ← supportKeys order xs
  let data := u.records (EvaluationLayers.support order E).code (endpoints ls)
  LabelQuery.finish w keys data

theorem labelPass_spec (w : ℕ) (ls : List (List (CNOT X))) :
    let t := labelPass order xs u w ls
    t.value = some (ls.flatten.flatMap fun g => [x.code g.control,x.code g.target]) ∧
    t.work ≤ labelPassCost m w E.card (2*ls.flatten.length) := by
  let o := EvaluationLayers.support order E
  obtain ⟨hv,hw⟩ := u.finish_spec o.code (endpoints ls) w
  have hl : (supportOrder order E).items.length = E.card :=
    o.length.trans (Fintype.card_coe _)
  rw [hl,endpoints_length] at hw
  obtain ⟨he,hb⟩ := supportKeys_spec order xs
  simp only [labelPass,Counted.bind_value,Counted.bind_work,he,WireOrder.scan_keys]
  refine ⟨hv.trans ?_,Nat.add_le_add hb hw⟩
  simp only [endpoints,List.map_flatMap,List.map_cons,List.map_nil]

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.TailProjection
open AdditiveFFT BitListing
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E : Finset (Finset I)} (xs : VisitOrder E) (jo : Fin (Fintype.card J) ≃ J)
    {m k : ℕ} (order : Fin m ≃ I) (x : J → J → Bits (Finset I))
    {d : ℕ} (hp : channels J I ≤ 2^d) (plan : TailPlan E k)

def middleEndpoints (w : ℕ) :=
  labelPass order xs (middleQuery E jo order x hp plan) w
    (middleLayers E order jo x hp plan).2

theorem middleEndpoints_spec (w : ℕ) (hm : m ≤ w)
    (hc : Nat.clog 2 (2*(middleLayers E order jo x hp plan).2.flatten.length + E.card) ≤ w) :
    let z := middleEndpoints xs jo order x hp plan w
    let ls := (middleLayers E order jo x hp plan).2
    let o := middleOrder E jo order x hp plan
    z.value = some (ls.flatten.flatMap fun g => [o.code g.control,o.code g.target]) ∧
    z.work ≤ (2*ls.flatten.length + E.card)*(30*(w+1)^2) := by
  obtain ⟨hv,hw⟩ := labelPass_spec order xs (middleQuery E jo order x hp plan) w
    (middleLayers E order jo x hp plan).2
  exact ⟨hv,hw.trans (labelPassCost_le hm hc)⟩

end QLDPCEncoding.TailProjection
