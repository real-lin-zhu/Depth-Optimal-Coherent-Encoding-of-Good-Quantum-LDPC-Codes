import QLDPCEncoding.KeyEncoder
import QLDPCEncoding.RoutedOutput

namespace QLDPCEncoding.AddressLevel.Recipe
open BitListing AdditiveFFT
attribute [local instance] AddressLevel.eqX

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)
    (u : Fin b → Bits A) (v : Fin f → Bits A)

def keyOutput (w t : ℕ) : Option (Counted (List Bool)) :=
  if ht : 256 ≤ t then
    let B := R.assemble (cardOrder (Equiv.refl (Fin r))) t ht ok
    (R.keyEncoder ok (cardOrder (Equiv.refl (Fin r))) labels D E p q m k w t ht).map
      (pack (faceOrder labels B.level).symm (faceRecords B.level labels D E u v []))
  else none


set_option maxHeartbeats 500000 in
theorem keyOutput_spec [Nonempty A] (hh : 0 < R.height) (w t : ℕ) (ht : 256 ≤ t) (hrt : r ≤ t) :
    let o := cardOrder (Equiv.refl (Fin r))
    let B := R.assemble o t ht ok
    ∀ ls y, B.encode o labels D E p q m k = some ls →
      (B.routedEncode o labels D E p q m k w).map
        (pack (faceOrder labels B.level).symm (faceRecords B.level labels D E u v [])) = some y →
      ∃ z, R.keyOutput ok labels D E p q m k u v w t = some z ∧
        z.value = y.value ∧
        z.work ≤ y.work+2*(((issuedMeter B.numbered).bound+1)*FastLine.callBudget (R.height+1) B.level.n ls.flatten.length ls.length +
          B.columnWork (Fintype.card (Fin r)) (Fintype.card A)) := by
  intro o B ls y hl hy
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨b,hb,hv,hw⟩ := R.keyEncoder_spec ok o labels D E p q m k w t ht hh (by simpa using hrt) ls a hl ha
  unfold keyOutput
  rw [dif_pos ht]
  dsimp only
  rw [hb]
  refine ⟨_,rfl,?_⟩
  simp only [pack,hv]
  exact ⟨rfl,(Nat.add_le_add_right hw _).trans_eq (Nat.add_right_comm _ _ _)⟩

end QLDPCEncoding.AddressLevel.Recipe
