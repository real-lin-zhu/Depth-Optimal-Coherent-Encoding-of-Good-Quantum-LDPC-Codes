import QLDPCEncoding.FieldLookup
import QLDPCEncoding.TailWordSize
import QLDPCEncoding.BinaryRead

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation LabelQuery FastLine

variable {I X : Type} [DecidableEq I] {m : ℕ} (order : Fin m ≃ I)
    {E : Finset (Finset I)} (xs : VisitOrder E)
    {x : WireOrder X} (u : LabelQuery (padded (supportOrder order E)) x)

def binaryPass {o : VisitOrder E} (u : LabelQuery (padded o) x) (w : ℕ)
    (ls : List (List (CNOT X))) : Counted (Option (List (List Bool))) := do
  let keys ← supportKeys order xs
  let data := u.records (paddedKey (WireOrder.raw xs inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ E))).code) (endpoints ls)
  let out := binaryFinish w (keys.map Nat.succ ++ [0]) data
  returnWithCost out (keys.length+1+data.length) w
where
  returnWithCost (out : Counted (Option (List (List Bool)))) (n w : ℕ) :=
    (⟨out.value,out.work+n*(2*w+2)⟩ : Counted _)

theorem binaryPass_spec (w : ℕ) (ls : List (List (CNOT X))) (hw : E.card+1 ≤ 2^w) :
    let t := binaryPass order xs u w ls
    t.value = some ((endpoints ls).map (fun i => digits w (x.code i))) ∧
    t.work ≤ (paddedPass order xs u w ls).work := by
  let o := EvaluationLayers.support order E
  have hl : (supportOrder order E).items.length = E.card :=
    o.length.trans (Fintype.card_coe _)
  have hz : (padded (supportOrder order E)).items.length ≤ 2^w := by
    simpa [padded,hl] using hw
  obtain ⟨hv,hb⟩ := u.binaryFinish_spec (paddedKey o.code) (endpoints ls) w hz
  rw [padded_keys] at hv hb
  have he := (supportKeys_spec order xs).1
  have keyEq : (WireOrder.raw xs inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ E))).code = o.code := rfl
  simp only [binaryPass,paddedPass,keyEq,Counted.bind_value,Counted.bind_work,he,
    paddedPass.returnWithCost,binaryPass.returnWithCost]
  rw [WireOrder.scan_keys]
  exact ⟨hv,Nat.add_le_add_left (Nat.add_le_add_right hb _) _⟩

def fieldPass {o : VisitOrder E} (u : LabelQuery (padded o) x) (a : Fields u (110+20*m)) (w : ℕ)
    (ls : List (List (CNOT X))) : Counted (Option (List (List Bool))) := do
  let keys ← supportKeys order xs
  let key :=  (paddedKey (WireOrder.raw xs inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ E))).code)
  let out := a.lookup w (keys.map Nat.succ ++ [0]) key (endpoints ls)
  returnWithCost out (keys.length+1+(endpoints ls).length) w
where
  returnWithCost (out : Counted (Option (List (List Bool)))) (n w : ℕ) :=
    (⟨out.value,out.work+n*(2*w+2)⟩ : Counted _)

theorem fieldPass_spec (a : Fields u (110+20*m)) (w : ℕ) (hx : x.tag.bound ≤ 2^w) (ls : List (List (CNOT X))) (hw : E.card+1 ≤ 2^w) :
    let t := fieldPass order xs u a w ls
    t.value = some ((endpoints ls).map (fun i => digits w (x.code i))) ∧
    t.work ≤ (12+2*m)*(paddedPass order xs u w ls).work := by
  let o := EvaluationLayers.support order E
  have hl : (supportOrder order E).items.length = E.card :=
    o.length.trans (Fintype.card_coe _)
  have hz : (padded (supportOrder order E)).items.length ≤ 2^w := by
    simpa [padded,hl] using hw
  obtain ⟨hv,hb⟩ := a.lookup_spec w hx hz (paddedKey o.code) (endpoints ls)
  rw [padded_keys] at hv hb
  have he := (supportKeys_spec order xs).1
  have keyEq : (WireOrder.raw xs inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ E))).code = o.code := rfl
  simp only [fieldPass,paddedPass,keyEq,Counted.bind_value,Counted.bind_work,he,
    paddedPass.returnWithCost,fieldPass.returnWithCost]
  rw [WireOrder.scan_keys]
  rw [show (u.records (paddedKey o.code) (endpoints ls)).length = (endpoints ls).length from List.length_map _]
  rw [mul_add (12+2*m),mul_add (12+2*m)]
  exact ⟨hv,Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.add_le_add hb (Nat.le_mul_of_pos_left _ (by omega)))⟩

theorem codes_injective (w : ℕ) (hx : x.tag.bound ≤ 2^w) :
    Function.Injective (fun i => digits w (x.code i)) := by
  intro i j he
  have hi : x.code i < 2^w := lt_of_lt_of_le (x.tag.encode i).isLt hx
  have hj : x.code j < 2^w := lt_of_lt_of_le (x.tag.encode j).isLt hx
  have a := (BinaryAddress.same_spec w _ _ hi hj).1
  dsimp only at he
  rw [he,(BinaryAddress.same_spec w _ _ hj hj).1] at a
  exact x.code.injective (of_decide_eq_true (a.symm.trans (decide_eq_true rfl)))

end QLDPCEncoding.AdditiveFFT

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation FastLine LabelQuery

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommGroup G] [Fintype G] [DecidableEq G] {m k p : ℕ}

theorem binaryEndpoints (E : Finset (Finset I)) (order : Fin m ≃ I)
    (jo : Fin (Fintype.card J) ≃ J) (x : J → J → Bits (Finset I))
    (hp : channels J I ≤ 2^p) (plan : TailPlan E k) (e : Finset I ≃ G)
    (hm : 2 ≤ m) (hd : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k)
    (hj : 1 ≤ Fintype.card J) (hu : Fintype.card J ≤ m^2)
    (he : p = Nat.clog 2 (Fintype.card J*(m+1)))
    {y : TailImage (J × G)} (hy : tailLayers E e order jo x hp plan = some y)
    (u : LabelQuery (padded (supportOrder order E)) (endpointOrder jo order e y.1)) :
    let w := passWidth m y.2.flatten.length
    let key := fun i => digits w ((endpointOrder jo order e y.1).code i)
    let out := binaryPass order (supportOrder order E) u w y.2
    Function.Injective key ∧ out.value = some ((endpoints y.2).map key) ∧
      out.work ≤ (paddedPass order (supportOrder order E) u w y.2).work := by
  intro w key out
  have hi : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
  have hs : E.card ≤ 2^m := by simpa [hi] using Finset.card_le_univ E
  have hw : m+1 ≤ w := by unfold w passWidth; omega
  have hw' : E.card+1 ≤ 2^w := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    rw [pow_succ]
    have : 1 ≤ 2^m := Nat.one_le_two_pow
    omega
  exact ⟨codes_injective w (endpoint_width E order jo x hp plan e hm hd hj hu he hy),
    binaryPass_spec order _ u w y.2 hw'⟩

set_option maxHeartbeats 1000000 in
theorem realizedTailPass (E : Finset (Finset I)) (order : Fin m ≃ I)
    (jo : Fin (Fintype.card J) ≃ J) (x : J → J → Bits (Finset I))
    (hp : channels J I ≤ 2^p) (plan : TailPlan E k) (e : Finset I ≃ G)
    (hm : 2 ≤ m) (hd : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k)
    (hj : 1 ≤ Fintype.card J) (hu : Fintype.card J ≤ m^2)
    (he : p = Nat.clog 2 (Fintype.card J*(m+1)))
    {y : TailImage (J × G)} (hy : tailLayers E e order jo x hp plan = some y) :
    let xs := supportOrder order E
    let ys := supportOrder order (dual E)
    let w := passWidth m y.2.flatten.length
    let key := fun i => digits w ((endpointOrder jo order e y.1).code i)
    ∃ u : LabelQuery (padded xs) (endpointOrder jo order e y.1),
      tailEndpoints xs e order jo hp plan ys (rankData (cardOrder order) x) (passWidth m) =
        some (y,paddedPass order xs u w y.2) ∧
      Function.Injective key ∧
      (binaryPass order xs u w y.2).value = some ((endpoints y.2).map key) ∧
      (binaryPass order xs u w y.2).work ≤ (paddedPass order xs u w y.2).work ∧
      ∃ a : Fields u (110+20*m), (fieldPass order xs u a w y.2).value = some ((endpoints y.2).map key) ∧
        (fieldPass order xs u a w y.2).work ≤ (12+2*m)*(paddedPass order xs u w y.2).work := by
  intro xs ys w key
  suffices ∃ u : LabelQuery (padded xs) (endpointOrder jo order e y.1),
      tailEndpoints xs e order jo hp plan ys (rankData (cardOrder order) x) (passWidth m) =
        some (y,paddedPass order xs u w y.2) ∧ Nonempty (Fields u (110+20*m)) by
    obtain ⟨u,h,⟨a⟩⟩ := this
    obtain ⟨hi,hv,hb⟩ := binaryEndpoints E order jo x hp plan e hm hd hj hu he hy u
    refine ⟨u,h,hi,hv,hb,a,fieldPass_spec order xs u a w
      (endpoint_width E order jo x hp plan e hm hd hj hu he hy) y.2 ?_⟩
    have hI : Fintype.card I = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin _)
    have hs : E.card ≤ 2^m := by simpa [hI] using Finset.card_le_univ E
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m+1 ≤ w by unfold w passWidth; omega))
    rw [pow_succ]
    have : 1 ≤ 2^m := Nat.one_le_two_pow
    omega
  unfold tailLayers at hy
  obtain ⟨a,ha,hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨c,hc,hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨wa⟩ := coordinateWords E order plan hm hd ha
  obtain ⟨wc⟩ := coordinateWords (dual E) order plan.other hm hd hc
  cases hy
  unfold tailEndpoints xs ys
  rw [coordinatesAt_eq,coordinatesAt_eq,ha,hc]
  cases plan with
  | low h₁ h₂ =>
    simp only [middleBits,productFrom_eq]
    exact ⟨tailQuery E jo order (.low h₁ h₂) e xs p a.1 c.1,rfl,⟨tailFields E jo order (.low h₁ h₂) xs e p a.1 c.1 wa wc⟩⟩
  | high h₁ h₂ =>
    simp only [middleBits,highFrom_eq]
    exact ⟨tailQuery E jo order (.high h₁ h₂) e xs p a.1 c.1,rfl,⟨tailFields E jo order (.high h₁ h₂) xs e p a.1 c.1 wa wc⟩⟩

end QLDPCEncoding.TailProjection
