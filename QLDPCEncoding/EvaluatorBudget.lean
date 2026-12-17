import QLDPCEncoding.EvaluationOutput
import QLDPCEncoding.EvaluationSpace

namespace QLDPCEncoding.AdditiveFFT
open BitListing

theorem layerCapacity {X : Type} [Fintype X] {ls : List (List (CNOT X))}
    (hv : CNOT.ValidLayers ls) : ls.flatten.length ≤ ls.length * Fintype.card X := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hn : (l.map CNOT.control).Nodup :=
      List.pairwise_map.mpr ((hv l (by simp)).imp (fun h => h.1))
    have hh : l.length ≤ Fintype.card X := by
      simpa using hn.length_le_card
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    omega

def evaluatorLookupFactor (m w : ℕ) :=
  2*((73728*m+18)*((10*(2*m+17)+10)*(w+1))) +
  (73728*m+4096*m)*(10*w+10) +
  26*(1+2*(4096*m)+73728*m*(1+2*(m+5)))

set_option maxHeartbeats 800000 in
theorem evaluatorBudget {X : Type} [Fintype X] {m : ℕ} (w : ℕ)
    (o : WireOrder X) {ls : List (List (CNOT X))} (hv : CNOT.ValidLayers ls)
    (hn : Fintype.card X ≤ 18*2^m) (hd : ls.length ≤ 4096*m) :
    Nat.clog 2 (ls.flatten.length + o.items.length) ≤ 2*m+17 ∧
    outputBudget w o.items.length ls.flatten.length ls.length o.items.length ≤
      2^m * evaluatorLookupFactor m w := by
  rw [o.length]
  have hq : 1 ≤ 2^m := Nat.one_le_two_pow
  have hw : Nat.clog 2 (Fintype.card X) ≤ m+5 := Nat.clog_le_of_le_pow (hn.trans (by
    rw [pow_add,mul_comm (2^m)]; exact Nat.mul_le_mul_right _ (by decide)))
  have hg : ls.flatten.length ≤ 73728*m*2^m :=
    (layerCapacity hv).trans ((Nat.mul_le_mul hd hn).trans_eq (by ring))
  have hs : ls.flatten.length + Fintype.card X ≤ (73728*m+18)*2^m := by
    rw [add_mul]; exact Nat.add_le_add hg hn
  have hc : Nat.clog 2 (ls.flatten.length + Fintype.card X) ≤ 2*m+17 := by
    apply Nat.clog_le_of_le_pow
    rw [show 2*m+17 = (m+17)+m by omega,pow_add,pow_add]
    have h := Nat.lt_two_pow_self (n := m)
    exact hs.trans (Nat.mul_le_mul_right _ (by norm_num; omega))
  refine ⟨hc,?_⟩
  have he := hd.trans (Nat.le_mul_of_pos_right _ hq)
  unfold outputBudget resolveBudget fetchBudget
  refine le_trans (b := 2*((73728*m+18)*2^m*((10*(2*m+17)+10)*(w+1))) +
    (73728*m*2^m+4096*m*2^m)*(10*w+10) +
    26*(2^m+2*(4096*m*2^m)+73728*m*2^m*(1+2*(m+5)))) ?_ ?_
  · gcongr
  · unfold evaluatorLookupFactor
    exact le_of_eq (by ring)

def directoryFactor (m w : ℕ) := ((forestRate m m m + 62)*20 + 114)*(w+1)^2

def evaluatorOutputFactor (m w : ℕ) := directoryFactor m w + evaluatorLookupFactor m w

theorem directoryBound {m : ℕ} {X : Type} [Fintype X] (w : ℕ)
    (o : WireOrder X) (h : o.Light m (forestRate m m m + 62))
    (hn : Fintype.card X ≤ 18*2^m) :
    o.directoryWork w ≤ 2^m * directoryFactor m w := by
  have hs : o.size ≤ 18*2^m := o.length.trans_le hn
  have hq : 1 ≤ 2^m := Nat.one_le_two_pow
  have hv := Nat.le_trans h (Nat.mul_le_mul_left _ (show 1+2^m+o.size ≤ 20*2^m by omega))
  have hc : 6*(1+o.size) ≤ 114*2^m := by omega
  unfold WireOrder.directoryWork
  rw [WireOrder.scan_length]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add hv hc))
  unfold directoryFactor
  exact le_of_eq (by ring)

theorem combinedBudget {X : Type} [Fintype X] {m : ℕ} (w : ℕ)
    (o : WireOrder X) {ls : List (List (CNOT X))} (hv : CNOT.ValidLayers ls)
    (hn : Fintype.card X ≤ 18*2^m) (hd : ls.length ≤ 4096*m)
    (h : o.Light m (forestRate m m m + 62)) :
    Nat.clog 2 (ls.flatten.length + o.items.length) ≤ 2*m+17 ∧
    o.directoryWork w + outputBudget w o.items.length ls.flatten.length ls.length o.items.length ≤
      2^m * evaluatorOutputFactor m w := by
  obtain ⟨hc,hw⟩ := evaluatorBudget w o hv hn hd
  rw [evaluatorOutputFactor,mul_add]
  exact ⟨hc,Nat.add_le_add (directoryBound w o h hn) hw⟩

def evaluatorWidth (m : ℕ) := (m+1)*(m+1)+2*m+17

theorem tagWidth {m : ℕ} {I : Type} [DecidableEq I] {E : Finset (Finset I)}
    (order : Fin m ≃ I) (p : EvaluationLayers E)
    (hf : p.workspace.order.Fits (forestFactor m m))
    (hw : p.workspace.order.items.length ≤ 14*2^m) :
    (p.forwardOrder order).tag.bound ≤ 2^evaluatorWidth m ∧
    (p.backwardOrder order).tag.bound ≤ 2^evaluatorWidth m := by
  have hh : p.workspace.order.tag.bound ≤ forestFactor m m * (14*2^m) :=
    Nat.le_trans hf (Nat.mul_le_mul_left _ hw)
  have hd : 2^evaluatorWidth m = forestFactor m m * (131072 * 2^m) := by
    unfold evaluatorWidth forestFactor treeFactor
    rw [pow_add,pow_add, two_mul,pow_add]
    norm_num
    ring
  have he : 2^m ≤ forestFactor m m * 2^m :=
    Nat.le_mul_of_pos_left _ (by unfold forestFactor treeFactor; positivity)
  rw [hd]
  change 2^m+(2^m+p.workspace.order.tag.bound) ≤ _ ∧
    2^m+(2^m+(2^m+(2^m+p.workspace.order.tag.bound))) ≤ _
  rw [mul_left_comm (forestFactor m m)] at hh ⊢
  omega

set_option maxHeartbeats 800000 in
theorem exportEvaluation {m k L : ℕ} {D : ℝ} {I : Type} [Fintype I] [DecidableEq I]
    (order : Fin m ≃ I) (E : Finset (Finset I)) (he : ∀ a ∈ E, a.card ≤ k)
    (hi : Fintype.card I = m) (hm : 1 ≤ m) (hL : L = Nat.clog 2 (m+2))
    (hk : D = (m:ℝ)/2-k) (hD : 128*Real.sqrt m*L ≤ D) :
    ∃ p, evaluationLayers order E he = some p ∧
      let w := evaluatorWidth m
      let a := p.forwardOrder order
      let b := p.backwardOrder order
      let z := p.exportBoth order w
      a.tag.bound ≤ 2^w ∧ b.tag.bound ≤ 2^w ∧
      Nat.clog 2 (p.forward.flatten.length + a.items.length) ≤ w ∧
      Nat.clog 2 (p.backward.flatten.length + b.items.length) ≤ w ∧
      z.1.value = some (layered (gate (p.forwardOrder order).position) p.forward).value ∧
      z.2.value = some (layered (gate (p.backwardOrder order).position) p.backward).value ∧
      z.1.work + z.2.work ≤ 2 * (2^m * evaluatorOutputFactor m w) := by
  obtain ⟨V,A,C,va,vc,_,_,da,dc,_,_,⟨o,e⟩,_⟩ := evaluationBoth order E he hi hm hL hk hD
  let p : EvaluationLayers E := ⟨⟨V,o⟩,A.layers,C.layers⟩
  let w := evaluatorWidth m
  obtain ⟨hf,hwork⟩ := evaluationSpace order E he hm hL hk hD (p := p) e
  obtain ⟨tu,tv⟩ := tagWidth order p hf (o.length.trans_le va)
  refine ⟨p,e,tu,tv,?_⟩
  obtain ⟨ea,ec,h⟩ := p.exportBoth_spec order w
  have hs : E.card ≤ 2^m := by simpa [hi] using Finset.card_le_univ E
  have ha : Fintype.card (AdditionWires E (Finset I) V.carrier) ≤ 18*2^m := by
    simp only [AdditionWires,Fintype.card_sum,Fintype.card_finset,hi,Fintype.card_coe]
    omega
  have hc : Fintype.card (BorrowedReadout.Wire (Finset I) E V.carrier) ≤ 18*2^m := by
    unfold BorrowedReadout.Wire
    simp only [AdditionWires,Fintype.card_sum,Fintype.card_finset,hi,Fintype.card_coe]
    omega
  have hsupp : (EvaluationLayers.support order E).Light m 1 :=
    WireOrder.lightRaw (congrArg (1 + ·) (EvaluationLayers.support order E).scan_length)
  have hmask : (WireOrder.masks order).Light m 1 :=
    WireOrder.lightRaw (WireOrder.masks_cost order).1
  have hfwd : (p.forwardOrder order).Light m (forestRate m m m+54) :=
    (hsupp.append (hmask.append hwork)).mono (by omega)
  have hbwd : (p.backwardOrder order).Light m (forestRate m m m+62) :=
    (hmask.append (hsupp.append (hmask.append (hsupp.append hwork)))).mono (by omega)
  obtain ⟨na,ba⟩ := combinedBudget w (p.forwardOrder order) A.valid ha (da.trans (by omega))
    (hfwd.mono (by omega))
  obtain ⟨nc,bc⟩ := combinedBudget w (p.backwardOrder order) C.valid hc (dc.trans (by omega)) hbwd
  have hw : 2*m+17 ≤ evaluatorWidth m := by unfold evaluatorWidth; omega
  refine ⟨na.trans hw,nc.trans hw,ea,ec,h.trans ?_⟩
  rw [two_mul]
  exact Nat.add_le_add ba bc

end QLDPCEncoding.AdditiveFFT
