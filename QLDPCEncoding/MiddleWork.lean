import QLDPCEncoding.EndpointCall
import QLDPCEncoding.SiteStream
import QLDPCEncoding.PoolPreparation

namespace QLDPCEncoding.FastLine
open TailEvaluation AdditiveFFT TailProjection

variable {J : Type} [Fintype J] [DecidableEq J] {m k d : ℕ}
    (jo : Fin (Fintype.card J) ≃ J) (data : RankData (Fin m) J)
    (hp : channels J (Fin m) ≤ 2^d)

def productSiteWork (E : Finset (Finset (Fin m))) (o : VisitOrder E) :=
  (cachedSites E o (channelOrder jo (Fin m))
    (fun s b a => data b.1 a.1 a.2 b.2 s.val) ((channelCard J (Fin m)).le.trans hp)).work

theorem productSiteWork_le (E : Finset (Finset (Fin m))) (o : VisitOrder E) :
    productSiteWork jo data hp E o ≤ sitesBudget (2^m) (Fintype.card J*(m+1)) d := by
  have hs : E.card ≤ 2^m := by simpa using Finset.card_le_univ E
  have hc : Fintype.card (J × Rank (Fin m)) = Fintype.card J*(m+1) := by
    rw [channelCard,channels,Fintype.card_fin]
  unfold productSiteWork
  apply (cachedSites_work _ _ _ _ _).trans
  rw [hc]
  exact sitesBudget_mono hs _ _

variable {E : Finset (Finset (Fin m))} (plan : TailPlan E k)

def planSiteWork :=
  let xs := supportOrder (Equiv.refl _) E
  match plan with
  | .low _ _ => productSiteWork jo data hp E xs
  | .high _ _ => productSiteWork jo (fun i j => data j i) hp (dual E) (dualOrder E xs)

/-- The support and its dual use complementary coordinate compilers.
The middle rank product is transposed for the upper support. -/
def middleWork :=
  let v := Equiv.refl (Fin m)
  let xs := supportOrder v E
  let ys := supportOrder v (dual E)
  let r := (WireOrder.numbered (channelOrder jo (Fin m))).toVisitOrder
  planSiteWork jo data hp plan +
    (plan.forestCharge m + plan.other.forestCharge m) +
    (plan.coordinateWork v xs + plan.other.coordinateWork v ys + plan.transformWork v xs r)

def halfMiddle (m a d : ℕ) :=
  sitesBudget (2^m) (a*(m+1)) d + sliceCharge m + 2^m*(1+m)^4*500

set_option maxHeartbeats 800000 in
theorem middleWork_le (hu : Fintype.card J ≤ m^2) :
    middleWork jo data hp plan ≤ halfMiddle m (Fintype.card J) d := by
  have ha : Fintype.card (J × Rank (Fin m)) ≤ (1+m)^3 := by
    rw [channelCard,channels,Fintype.card_fin,pow_succ _ 2,add_comm 1]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.pow_le_pow_left (by omega) _))
  apply Nat.add_le_add _ (plan.transformCharge_covers _ _ ha)
  apply Nat.add_le_add
  · cases plan with
    | low => exact productSiteWork_le jo data hp E (supportOrder (Equiv.refl _) E)
    | high => exact productSiteWork_le jo (fun i j => data j i) hp (dual E) (dualOrder E (supportOrder (Equiv.refl _) E))
  · rw [plan.pairCharge]; split <;> omega

theorem halfMiddle_le (m a : ℕ) :
    inputAllowance m a + NumericRows.headerWork m a +
      2*(halfMiddle m a (Nat.clog 2 (a*(m+1))) + matrixAllowance m a) ≤ middleCharge m a := by
  have hc := channelCharge_covers (m := m) (a := a) (d := a*(m+1))
    (Nat.le_mul_of_pos_right _ (by omega)) (le_refl _) (le_refl _)
  unfold halfMiddle middleCharge siteCharge transformCharge matrixAllowance
    inputAllowance NumericRows.headerWork
  dsimp only
  ring_nf at hc ⊢
  omega

end QLDPCEncoding.FastLine
