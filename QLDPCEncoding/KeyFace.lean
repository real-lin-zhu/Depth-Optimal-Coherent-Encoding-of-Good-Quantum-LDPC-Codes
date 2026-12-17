import QLDPCEncoding.RouteKeys

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

    {N : ℕ} (dest : Face A A G ≃ Fin N) (w : ℕ)

def keyShear (right : Bool) (z : NumericRows) :=
  let e := (Equiv.refl A).prodCongr (D.wires s G)
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  let l := cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go))
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  let t := if right then NumericRows.reindex r r f z else z
  placeKeys labels l r (if right then e else e.trans (exchange A G))
    dest w (D.loadRows s rows labels go gen right) t

theorem keyShear_eq (right : Bool) :
    D.keyShear s rows labels go gen dest w right (NumericRows.ofRows (callOrder rows go) c) =
      D.numericShear s rows labels go gen c dest w right := by
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  have hr : numericOrder r = callOrder rows go := quotient_order rows go
  rw [← hr]
  cases right <;> simp only [keyShear,numericShear,Bool.false_eq_true,↓reduceIte]
  · exact placeKeys_eq _ _ _ _ _ _ _ _
  · rw [← NumericRows.reindex_spec]
    exact placeKeys_eq labels _ r _ dest w (D.loadRows s rows labels go gen true)
      (relabelRows ((Equiv.refl I).prodCongr (Equiv.inv G)) c)

variable {J : Matrix I A Bit} (E : PivotPattern flip J) (q : E.Split)
    (u : LocalPlan D.localChange⁻¹) (v : LocalPlan E.localChange)
    (x z : TailImage (I × G))

def keyFace (l r : NumericRows) : Option (Counted (List (List (Fin N × Fin N)))) := do
  let a ← D.keyShear s rows labels go gen dest w false l
  let b ← E.keyShear q rows labels go (fun i => (gen i)⁻¹) dest w true r
  let o := (WireOrder.numbered (finProdFinEquiv.symm.trans (labels.prodCongr go))).toVisitOrder
  let l := u.spread o (Equiv.prodComm _ _)
  let r := v.spread o (rightPlacement A G)
  let out := transposePairs a.value ++ (transposePairs (l.map (List.map (point dest))) ++
    (b.value ++ r.map (List.map (point dest))))
  return ⟨out,a.work+b.work+(1+out.length+out.flatten.length)*(12*w+12)⟩

theorem keyFace_eq :
    D.keyFace s rows labels go gen dest w E q u v
        (NumericRows.ofRows (callOrder rows go) x) (NumericRows.ofRows (callOrder rows go) z) =
      D.numericFace s rows labels go gen dest w E q u v x z := by
  unfold keyFace numericFace
  rw [keyShear_eq,keyShear_eq]

end QLDPCEncoding.PivotPattern
