import QLDPCEncoding.NumericRows

namespace QLDPCEncoding.TailProjection
open FastLine AdditiveFFT BitListing

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommGroup G] [Fintype G] [DecidableEq G]
  {E : Finset (Finset I)} (xs : VisitOrder E) (e : Finset I ≃ G)
  {m k : ℕ} (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
  (x : J → J → Bits (Finset I)) {d : ℕ} (hp : channels J I ≤ 2^d) (plan : TailPlan E k)

variable (ys : VisitOrder (dual E))

/-- Charge the support lookup and sequential reconstruction of layer boundaries.
The symbolic gates and child workspace keys are inputs to this pass. -/
def numericTail (data : TailEvaluation.RankData I J) (width : ℕ → ℕ) : Option (Counted NumericRows) :=
  match tailEndpoints xs e order jo hp plan ys data width with
  | some (y,t) =>
    let w := width y.2.flatten.length
    t.value.map fun ks =>
      ⟨NumericRows.rebuild y.1.order.scan (y.2.map List.length) ks,
        t.work+(1+y.2.length+ks.length)*(8*w+8)⟩
  | none => none

theorem numericTail_spec (width : ℕ → ℕ)
    (hx : xs = supportOrder order E) (hy : ys = supportOrder order (dual E)) {y : TailImage (J × G)}
    (h : tailLayers E e order jo x hp plan = some y) :
    let w := width y.2.flatten.length
    m ≤ w → Nat.clog 2 (2*y.2.flatten.length+(E.card+1)) ≤ w →
    ∃ z, numericTail xs e order jo hp plan ys (TailEvaluation.rankData (cardOrder order) x) width = some z ∧
      z.value = NumericRows.ofRows (kernelLabels jo order e) y ∧
      z.work ≤ (1+y.2.length+2*y.2.flatten.length+E.card)*(40*(w+1)^2) := by
  intro w hm hc
  obtain ⟨t,ht,hv,hw⟩ := tailEndpoints_spec xs e order jo x hp plan ys width hx hy h
  unfold numericTail
  rw [ht]
  simp only [hv,Option.map_some,Option.some.injEq,exists_eq_left']
  constructor
  · exact NumericRows.rebuild_spec _ _
  · let f := (endpointOrder jo order e y.1).code
    have hl : (y.2.flatten.flatMap fun g => [f g.control,f g.target]).length =
        2*y.2.flatten.length := by
      have he : (endpoints y.2).map f =
          y.2.flatten.flatMap fun g => [f g.control,f g.target] := by
        simp only [endpoints,List.map_flatMap,List.map_cons,List.map_nil]
      rw [← he,List.length_map,endpoints_length]
    unfold f at hl
    rw [hl]
    have hb := hw.trans (Nat.add_le_add_right (labelPassCost_le hm hc) _)
    let q := 1+y.2.length+2*y.2.flatten.length+E.card
    have hu : 2*y.2.flatten.length+(E.card+1) ≤ q := by unfold q;omega
    have hu' : E.card+1+2*y.2.flatten.length ≤ q := by unfold q;omega
    have hu'' : 1+y.2.length+2*y.2.flatten.length ≤ q := by unfold q;omega
    apply (Nat.add_le_add_right hb _).trans
    calc
      _ ≤ q*(30*(w+1)^2) + q*(2*w+2) + q*(8*w+8) := by gcongr
      _ ≤ q*(40*(w+1)^2) := by ring_nf; omega

end QLDPCEncoding.TailProjection
