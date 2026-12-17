import QLDPCEncoding.DirectoryJoin
import QLDPCEncoding.DegreeTailEvaluation

namespace QLDPCEncoding.AdditiveFFT
open EvalTree Finset WireOrder
variable {m L B k : ℕ} {D : ℝ}

theorem slicedSpace {P U : Type} [DecidableEq P] [DecidableEq U] [Fintype P] [Fintype U]
    (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (s : Settings m L B (2^m) D) (hs : B*L^3 ≤ m)
    (hp : Fintype.card P = 3*L) (hu : Fintype.card U + 3*L = m)
    (hk : D = (m:ℝ)/2-k) (hb : D/(16*m)*B ≤ 2)
    {x : AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U))}
    (h : slicedLayers po vo m L B k (2^m) = some x) :
    x.1.order.Fits (forestFactor m B) ∧
      x.1.order.Light m (forestRate L B L+38) := by
  let a : Task := ⟨⟨U⟩,k,vo⟩
  have ha : a.dim + 3*L = m := hu
  let t := fun _ : Finset P => a
  have hv : 2^(3*L)*a.volume = 2^m := by rw [Task.volume,← pow_add,add_comm,ha]
  have hvol : volume t = 2^m := by
    simp only [volume,t,sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,hp]
    exact hv
  have hr := sliceReady s hs hk hb a ha rfl hv
  unfold slicedLayers familyLayers at h
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
  have hf := forestSpace s hk L t (WireOrder.masks po).toVisitOrder
    (fun _ => hr) hvol.le hz
  have hq : 2^m ≤ forestFactor m B := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hw := hf.append ((WireOrder.denseNumbered (Equiv.refl (Fin (3*2^m)))).mono
    (Nat.one_le_two_pow.trans hq))
  have hi : (WireOrder.masks po).tag.bound * 2^a.dim ≤ forestFactor m B := by
    change 2^Fintype.card P * 2^a.dim ≤ _
    rw [hp]
    exact hv.le.trans hq
  have hx := (WireOrder.fitsFamily (WireOrder.masks po) (fun _ => a.inputs.order)
    (fun _ => inputSpace a)).mono hi
  have he := (WireOrder.fitsFamily (WireOrder.active vo k) (fun _ => WireOrder.empty)
    (fun _ => WireOrder.fitsEmpty (b := 0))).mono (b := forestFactor m B)
    (by rw [mul_zero]; exact Nat.zero_le (forestFactor m B))
  refine ⟨hx.append (he.append hw),?_⟩
  have hf' : z.memory.order.Light m (forestRate L B L) :=
    forestDirectory s hk L t (WireOrder.masks po).toVisitOrder (fun _ => hr) hvol.le hz
  have hw' := hf'.append (lightRaw (numbered_cost (Equiv.refl (Fin (3*2^m)))).1)
  have hp' : (WireOrder.masks po).size ≤ 2^m := by
    rw [(masks_cost po).2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx' := lightRows (WireOrder.masks po) (fun _ => WireOrder.active vo k)
    (masks_cost po).1 hp' (fun _ => active_cost vo k)
  have he' := lightRows (WireOrder.active vo k) (fun _ => WireOrder.empty)
    (active_cost vo k) (lightActive vo k (show Fintype.card U ≤ m by omega)) (fun _ => rfl)
  exact (hx'.append (he'.append hw')).mono (by omega)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem evaluationSpace (order : Fin m ≃ I) (E : Finset (Finset I))
    (he : ∀ a ∈ E, a.card ≤ k) (hm : 1 ≤ m) (hL : L = Nat.clog 2 (m+2))
    (hk : D = (m:ℝ)/2-k) (hD : 128*Real.sqrt m*L ≤ D)
    {p : EvaluationLayers E} (h : evaluationLayers order E he = some p) :
    p.workspace.order.Fits (forestFactor m m) ∧
      p.workspace.order.Light m (forestRate m m m + 46) := by
  unfold evaluationLayers at h
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
  change y.1.order.Fits _ ∧ y.1.order.Light _ _
  unfold forwardLayers at hy
  simp only [← hL] at hy
  split at hy
  next hl =>
    obtain ⟨s,hs,_,hb⟩ := integerParameters hm hl hL (hk ▸ hD)
    unfold fastLayers at hy
    split at hy
    next hp =>
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨hw,hwc⟩ := slicedSpace _ _ s hs (Fintype.card_fin _)
        (by rw [Fintype.card_fin]; omega) rfl hb hz
      have hq : 2^m ≤ forestFactor m (intervalRounds m k) :=
        Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      have ha : (WireOrder.active order k).Fits (2^m) := by
        have hn := List.length_pos_of_mem ((WireOrder.active order k).all ⟨∅,by simp⟩)
        exact Nat.le_mul_of_pos_right _ hn
      have hb' : intervalRounds m k ≤ m :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^3)).trans hs
      constructor
      · exact ((ha.mono hq).append (WireOrder.fitsEmpty.append hw)).mono
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left _ (Nat.succ_le_succ hb'))))
      · have hn : forestRate L (intervalRounds m k) L ≤ forestRate m m m := by
          unfold forestRate treeRate
          gcongr <;> omega
        exact ((lightRaw (active_cost order k)).append (lightEmpty.append hwc)).mono (by omega)
    · contradiction
  · cases hy
    exact ⟨WireOrder.fitsEmpty,lightEmpty.mono (by omega)⟩

end QLDPCEncoding.AdditiveFFT
