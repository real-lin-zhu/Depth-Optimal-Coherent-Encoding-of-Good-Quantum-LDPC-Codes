import QLDPCEncoding.KeyFace
import QLDPCEncoding.FaceSizes
import QLDPCEncoding.RoutedEncoder

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine AdditiveFFT TailProjection
attribute [local instance] AddressLevel.eqX

theorem relabel_same {I : Type} (x : TailImage I) :
    relabelRows (Equiv.refl I) x = x := by
  rcases x with ⟨b,l⟩
  unfold relabelRows
  congr 1
  unfold CNOT.embedLayers
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro a _
  change _ = a
  conv => rhs; rw [← List.map_id a]
  apply List.map_congr_left
  intro g _
  have he : ∀ i : I ⊕ (I ⊕ b.carrier),
      ((Equiv.refl I).sumCongr ((Equiv.refl I).sumCongr (Equiv.refl b.carrier))) i = i := by
    rintro (i|i|i) <;> rfl
  simp only [CNOT.embed,Equiv.toEmbedding_apply,he,id_eq]

variable {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A]
    (R : Recipe A) (ok : R.Sound)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)
    (w t : ℕ) (ht : 256 ≤ t)

def keyEncoder :=
  let B := R.assemble rows t ht ok
  letI := B.issued.finite
  letI := B.level.ops.group B.issued.legal
  match R.pivotEndpoints ok rows labels t ht D E with
  | some (u,v) =>
    (D.keyFace p rows labels B.level.order B.level.label (faceOrder labels B.level).symm w
      E q m k u.value v.value).map fun (y : Counted (List (List (Fin _ × Fin _)))) => (⟨y.value,y.work+(u.work+v.work)⟩ : Counted _)
  | none => none

set_option maxHeartbeats 500000 in
theorem keyEncoder_spec [Nonempty A] (hh : 0 < R.height) (hrt : Fintype.card I ≤ t) :
    let B := R.assemble rows t ht ok
    ∀ ls y, B.encode rows labels D E p q m k = some ls →
      B.routedEncode rows labels D E p q m k w = some y →
      ∃ z, R.keyEncoder ok rows labels D E p q m k w t ht = some z ∧
        z.value = y.value ∧
        z.work ≤ y.work+2*(((issuedMeter B.numbered).bound+1)*callBudget (R.height+1) B.level.n ls.flatten.length ls.length +
          B.columnWork (Fintype.card I) (Fintype.card A)) := by
  intro B ls y hl hy
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  obtain ⟨x,z,_,he,_⟩ := B.routedEncode_spec rows labels D E p q m k w Fintype.card_pos hl
  obtain ⟨u,v,hu,hvu,hvv,hwu,hwv⟩ := R.pivotEndpoints_spec ok rows labels t ht D E hh hrt x z he
  unfold Bundle.routedEncode at hy
  unfold Bundle.encode at hl
  have hid : (Equiv.refl I).prodCongr (Equiv.refl B.level.X) = Equiv.refl _ := rfl
  simp only [he,hid,relabel_same] at hy hl
  obtain ⟨hg,hd⟩ := D.face_size p rows labels B.level.order B.level.label E q m k x z hl
  unfold keyEncoder
  dsimp only
  rw [hu]
  dsimp only
  rw [hvu,hvv,PivotPattern.keyFace_eq,hy]
  refine ⟨⟨y.value,y.work+(u.work+v.work)⟩,rfl,rfl,Nat.add_le_add_left ?_ _⟩
  rw [two_mul]
  apply Nat.add_le_add (hwu.trans (Nat.add_le_add_right _ _)) (hwv.trans (Nat.add_le_add_right _ _))
  all_goals exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (passBudget_mono (by omega) (by omega))))

end QLDPCEncoding.AddressLevel.Recipe
