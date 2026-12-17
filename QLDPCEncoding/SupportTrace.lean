import QLDPCEncoding.MiddleWork
import QLDPCEncoding.TailMoves
import QLDPCEncoding.SupportWords
import QLDPCEncoding.RecordPrice

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT TailEvaluation TailProjection LabelQuery

/-- A support pass records the binary endpoint stream of the same symbolic
tail layers that are lowered to the numeric rows in this branch. -/
inductive SupportTrace {A : Type} [Fintype A] [DecidableEq A] {m : ℕ}
    (jo : Fin (Fintype.card A) ≃ A) (x : A → A → Bits (Finset (Fin m))) :
    NumericRows → ℕ → Prop
  | emit {K : Type} [CommGroup K] [Fintype K] [DecidableEq K]
      {k d : ℕ} {E : Finset (Finset (Fin m))}
      (e : Finset (Fin m) ≃ K) (hp : channels A (Fin m) ≤ 2^d)
      (plan : TailPlan E k) (y : TailImage (A × K))
      (forest : 64 ≤ Nat.clog 2 (m+2) → SlicePlan m k (Nat.clog 2 (m+2)))
      (hy : tailLayers E e (Equiv.refl _) jo x hp plan = some y)
      (u : LabelQuery (padded (supportOrder (Equiv.refl _) E))
        (endpointOrder jo (Equiv.refl _) e y.1)) (a : Fields u (110+20*m))
      (source : tailEndpoints (supportOrder (Equiv.refl _) E) e (Equiv.refl _) jo hp plan
        (supportOrder (Equiv.refl _) (dual E)) (rankData (cardOrder (Equiv.refl _)) x)
        (passWidth m) = some (y,paddedPass (Equiv.refl _) (supportOrder (Equiv.refl _) E) u
          (passWidth m y.2.flatten.length) y.2))
      {moves : ℕ} (assembly : StageMoves.emit E e (Equiv.refl _) jo hp plan
        (rankData (cardOrder (Equiv.refl _)) x) = some ⟨y,moves⟩)
      (keys : (supportWords u y.2).value =
        (supportNumbers u y.2).map (digits (m+1)))
      (fits : ∀ i ∈ supportNumbers u y.2, i < 2^(m+1))
      (entries : (matrixStream jo x plan).value = matrixValues jo x plan)
      (hi : Function.Injective (fun i => digits (passWidth m y.2.flatten.length)
        ((endpointOrder jo (Equiv.refl _) e y.1).code i)))
      (he : (fieldPass (Equiv.refl _) (supportOrder (Equiv.refl _) E) u a
        (passWidth m y.2.flatten.length) y.2).value =
        some ((endpoints y.2).map (fun i => digits (passWidth m y.2.flatten.length)
          ((endpointOrder jo (Equiv.refl _) e y.1).code i)))) :
      SupportTrace jo x (ofRows (kernelLabels jo (Equiv.refl _) e) y)
        (moves + ((supportWords u y.2).work + (fieldPass (Equiv.refl _) (supportOrder (Equiv.refl _) E) u a
          (passWidth m y.2.flatten.length) y.2).work)
          + (middleWork jo (rankData (cardOrder (Equiv.refl _)) x) hp plan +
             (matrixStream jo x plan).work))

variable {A K : Type} [Fintype A] [DecidableEq A] [CommGroup K] [Fintype K] [DecidableEq K]
    {m k d : ℕ} {E : Finset (Finset (Fin m))}
    (jo : Fin (Fintype.card A) ≃ A) (e : Finset (Fin m) ≃ K)
    (x : A → A → Bits (Finset (Fin m))) (hp : channels A (Fin m) ≤ 2^d)
    (plan : TailPlan E k)

set_option maxHeartbeats 1200000 in
theorem supportTrace_spec (hm : 2 ≤ m)
    (hd : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k)
    (hj : 1 ≤ Fintype.card A) (hu : Fintype.card A ≤ m^2)
    (he : d = Nat.clog 2 (Fintype.card A*(m+1)))
    {y : TailImage (A × K)} (hy : tailLayers E e (Equiv.refl _) jo x hp plan = some y)
    {xs : VisitOrder E} {ys : VisitOrder (dual E)}
    (hx : xs = supportOrder (Equiv.refl _) E)
    (hz : ys = supportOrder (Equiv.refl _) (dual E))
    {z : Counted NumericRows}
    (ht : tailPass jo e hp xs ys plan (rankData (cardOrder (Equiv.refl _)) x) = some z) :
    ∃ cost, SupportTrace jo x (ofRows (kernelLabels jo (Equiv.refl _) e) y) cost ∧
      cost ≤ ((44+Fintype.card A)+(13+2*m))*z.work + (halfMiddle m (Fintype.card A) d + matrixAllowance m (Fintype.card A)) := by
  obtain ⟨u,htail,hi,_,_,a,ha,hb⟩ := realizedTailPass E (Equiv.refl _) jo x hp plan e
    hm hd hj hu he hy
  have forest : 64 ≤ Nat.clog 2 (m+2) → SlicePlan m k (Nat.clog 2 (m+2)) :=
    fun hl => sliceCharge_covers (by omega) hl rfl hd
  obtain ⟨hmv,hmw⟩ := matrixStream_spec jo x plan
  obtain ⟨keys,fits⟩ := supportWords_spec u y.2
  have hkeys := supportWords_work u (passWidth m y.2.flatten.length)
    (by unfold passWidth; nlinarith) y.2
  obtain ⟨moves,assembly,bound⟩ := StageMoves.emit_spec E e (Equiv.refl _) jo x hp plan hj hy
  refine ⟨_,.emit e hp plan y forest hy u a htail assembly keys fits hmv hi ha,
    Nat.add_le_add ?_ (Nat.add_le_add
      (middleWork_le jo (rankData (cardOrder (Equiv.refl _)) x) hp plan hu) hmw)⟩
  subst xs ys
  unfold tailPass numericTail at ht
  rw [htail] at ht
  dsimp only at ht
  obtain ⟨t,hk,rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨ks,hks,rfl⟩ := Option.map_eq_some_iff.mp hk
  rw [add_mul (44+Fintype.card A)]
  apply Nat.add_le_add
  · have heq := (paddedPass_spec (Equiv.refl _) (supportOrder (Equiv.refl _) E) u
      (passWidth m y.2.flatten.length) y.2).1
    have hl : ks.length = 2*y.2.flatten.length := by
      rw [Option.some.inj (hks.symm.trans heq)]
      induction y.2.flatten with
      | nil => rfl
      | cons g l ih =>
        simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil]
        omega
    apply bound.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp only [StageMoves.slots]
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (by omega) (by omega)
  dsimp only
  rw [show 13+2*m = (12+2*m)+1 by omega,add_mul,one_mul,mul_add (12+2*m),mul_add (12+2*m),add_mul 12 _ (2*cutoffCost m)]
  omega

inductive SharedTrace (l u : NumericRows) : ℕ → Prop
  | both {J : Type} [Fintype J] [DecidableEq J] {dim : ℕ}
      (o : Fin (Fintype.card J) ≃ J) (mat : J → J → Bits (Finset (Fin dim)))
      {cp cl cu : ℕ} (pool : PoolTrace o mat cp)
      (lo : SupportTrace o mat l cl) (hi : SupportTrace o mat u cu) :
      SharedTrace l u (cp+cl+cu)

def SupportBudget (l u : NumericRows) (price n : ℕ) :=
  ∃ c, SharedTrace l u c ∧ ∀ w : ℕ, n ≤ 2^w → c ≤ price * recordPrice w

end QLDPCEncoding.FastLine.NumericRows
