import QLDPCEncoding.RoutedFace
import QLDPCEncoding.PivotDirectory

namespace QLDPCEncoding.SparseReadout
open AdditiveFFT FastLine TailProjection
variable {I J B P : Type} [Fintype I] [Fintype J] [Fintype B] [Nonempty B] [Fintype P]
    (lines : Fin (Fintype.card B) ≃ B) (left : Fin (Fintype.card I) ≃ I)
    (right : Fin (Fintype.card J) ≃ J) (e : B × (I ⊕ J) ≃ P)
    (xs : EdgeList I J) (a : TailImage J)

theorem placed_size {ls} (hl : placeLines lines left right e xs a = some ls) :
    a.2.flatten.length ≤ ls.flatten.length ∧ a.2.length ≤ ls.length := by
  let L := orderedRead xs (WireOrder.numbered right).toVisitOrder a.2
  have h : a.2.flatten.length ≤ L.flatten.length ∧ a.2.length ≤ L.length := by
    simp only [L,orderedRead,List.flatten_append,List.length_append,CNOT.embedLayers_depth,
      CNOT.embedLayers_gateCount]
    omega
  unfold placeLines at hl
  split at hl
  · rename_i fit
    cases hl
    let step := fun b => CNOT.embedLayers (linePlace lines left right a.1.address.symm fit e b) L
    have counts (s : List B) : (s.flatMap step).flatten.length = s.length*L.flatten.length ∧
        (s.flatMap step).length = s.length*L.length := by
      induction s with
      | nil => simp
      | cons b s ih =>
        simp only [List.flatMap_cons,List.flatten_append,List.length_append,ih.1,ih.2,
          List.length_cons,Nat.succ_mul,step,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth]
        omega
    have hb : 0 < Fintype.card B := Fintype.card_pos
    have hl : (sites lines).length = Fintype.card B := by simp [sites]
    obtain ⟨hg,hd⟩ := counts (sites lines)
    rw [hl] at hg hd
    have h₁ : L.flatten.length ≤ ((sites lines).flatMap step).flatten.length :=
      (Nat.le_mul_of_pos_left _ hb).trans_eq hg.symm
    have h₂ : L.length ≤ ((sites lines).flatMap step).length :=
      (Nat.le_mul_of_pos_left _ hb).trans_eq hd.symm
    exact ⟨h.1.trans h₁,h.2.trans h₂⟩
  · contradiction

end QLDPCEncoding.SparseReadout

namespace QLDPCEncoding.PivotPattern
open SparseReadout AdditiveFFT FastLine TailProjection
variable {A I G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Group G] [Fintype G] [DecidableEq G] {H : Matrix I A Bit} {flip : A → A}
    (D : PivotPattern flip H) (s : D.Split)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {n : ℕ} (go : Fin n ≃ G) (gen : A → G) (c : TailImage (I × G))

    {N : ℕ} (dest : Face A A G ≃ Fin N) (w : ℕ)

variable [Nonempty A]

theorem shear_size (right : Bool) {ls} (hl : D.shear s rows labels go gen c right = some ls) :
    c.2.flatten.length ≤ ls.flatten.length ∧ c.2.length ≤ ls.length := by
  let e := (Equiv.refl A).prodCongr (D.wires s G)
  let f := (Equiv.refl I).prodCongr (Equiv.inv G)
  let l := cardOrder (finProdFinEquiv.symm.trans (s.order.prodCongr go))
  let r := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr go))
  cases right <;> simp only [shear,Bool.false_eq_true,↓reduceIte] at hl ⊢
  · exact placed_size labels l r (e.trans (exchange A G)) (D.loadRows s rows labels go gen false) c hl
  · have h := placed_size labels l r e (D.loadRows s rows labels go gen true) (relabelRows f c) hl
    simpa only [relabelRows,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount] using h

variable {J : Matrix I A Bit} (E : PivotPattern flip J) (q : E.Split)
    (u : LocalPlan D.localChange⁻¹) (v : LocalPlan E.localChange)
    (x z : TailImage (I × G))

theorem face_size {ls}
    (hl : D.faceSchedule E s q u v rows labels go gen x z = some ls) :
    x.2.flatten.length+z.2.flatten.length ≤ ls.flatten.length ∧
      x.2.length+z.2.length ≤ ls.length := by
  unfold faceSchedule at hl
  obtain ⟨a,ha,hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨b,hb,hl⟩ := Option.bind_eq_some_iff.mp hl
  have he : a.flatten.length+b.flatten.length ≤ ls.flatten.length ∧
      a.length+b.length ≤ ls.length := by
    cases hl
    simp only [List.flatten_append,List.length_append,CNOT.transposeLayers_depth,
      CNOT.transposeLayers_gateCount]
    omega
  obtain ⟨g,h⟩ := D.shear_size s rows labels go gen x false ha
  obtain ⟨i,j⟩ := E.shear_size q rows labels go (fun i => (gen i)⁻¹) z true hb
  exact ⟨(Nat.add_le_add g i).trans he.1,(Nat.add_le_add h j).trans he.2⟩

end QLDPCEncoding.PivotPattern
