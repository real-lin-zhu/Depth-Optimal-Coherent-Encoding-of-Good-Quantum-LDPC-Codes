import QLDPCEncoding.StreamJoin
import QLDPCEncoding.RoutedLimit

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

/-- One input index, with a constant c fixed for the whole family.
The counter includes check generation, site selection, support lookups,
numeric record passes, physical routing and writing the joined streams. -/
def joinedListing (c t : ℕ) : Option (Counted (List Bool)) :=
  if ht : 256 ≤ t then
    let o := cardOrder (Equiv.refl (Fin r))
    let B := R.assemble o t ht ok
    let a := Fintype.card A
    let w := scheduleWidth c (a*(a*B.level.n)) B.level.n
    let sites := GroupEnumeration.siteOutput B.level labels D E B.digits
    do
      let checks ← R.digitStreams labels flip H J u v t
      let gates ← R.keyEncoder ok o labels D E p q m k w t ht
      return joinStreams checks sites gates
  else none

set_option maxHeartbeats 600000 in
theorem joinedListing_spec [Nonempty A] (c t : ℕ) (ht : 256 ≤ t) :
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    let w := scheduleWidth c n B.level.n
    ∀ checks old, R.digitStreams labels flip H J u v t = some checks →
      checks.value = ((writeRows (xRecords B.level labels flip H v)).value,
        (writeRows (zRecords B.level labels flip J u)).value) →
      R.keyOutput ok labels D E p q m k u v w t = some old →
      ∃ z, R.joinedListing ok labels D E p q m k u v c t = some z ∧
        z.value = old.value ∧ z.work ≤ checks.work+
          siteConstant R.height r*n*(1+Nat.log 2 n)^2+old.work := by
  rw [← assemble_card R ok (Equiv.refl (Fin r)) t ht]
  intro B a n w checks old hc hv ho
  unfold keyOutput at ho
  rw [dif_pos ht] at ho
  obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp ho
  let sites := GroupEnumeration.siteOutput B.level labels D E B.digits
  have hs := (GroupEnumeration.siteOutput_spec B.level labels D E B.digits).1
  have hw := GroupEnumeration.siteOutput_le B.level labels D E B.digits Fintype.card_pos
  obtain ⟨he,hb⟩ := joinStreams_spec (faceOrder labels B.level).symm
    (faceRecords B.level labels D E u v []) checks sites g
    (hv.trans (check_prefix B.level labels D E u v)) hs
  refine ⟨joinStreams checks sites g,?_,he,hb.trans
    (Nat.add_le_add_right (Nat.add_le_add_left hw _) _)⟩
  unfold joinedListing
  rw [dif_pos ht]
  dsimp only
  rw [hc,hg]
  rfl

end QLDPCEncoding.AddressLevel.Recipe
