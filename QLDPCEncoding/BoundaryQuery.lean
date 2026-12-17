import QLDPCEncoding.ForestAccess

namespace QLDPCEncoding.AdditiveFFT
open EvalTree VisitIndex TailEvaluation BinaryAddress
variable {K : Type} [Fintype K] [DecidableEq K] {m L B : ℕ} {D : ℝ}
    {t : K → Task} {o : VisitOrder K} {u : VisitIndex o}

def queryOutput (m : ℕ) (t : K → Task) (o : VisitOrder K)
    (path : K → RankProgram) (x : FamilyOut t) :=
  let mask := digits (m+1) ((VisitIndex.masks (t x.1).order).rank x.2)
  outputQuery m (outputTables t o m).value (path x.1) mask

def queryBoundary (trees : ∀ i, EvalTree m L D (t i) B) (o : VisitOrder K)
    (curr : K → RankProgram) (next : (nextFamily trees).labels.carrier → RankProgram) :
    BatchMemory trees → Counted (List Bool)
  | .inl y => queryOutput m (nextFamily trees).task (nextOrder trees o) next
      ((nextFamily trees).dst.symm y)
  | .inr x =>
    let r := queryOutput m t o curr x
    let z := plus (digits (m+1) (volume (nextFamily trees).task)) r.value false
    ⟨z.value,r.work+(m+1)+z.work⟩

structure BankPaths (trees : ∀ i, EvalTree m L D (t i) B) (o : VisitOrder K)
    (u : VisitIndex o) (v : VisitIndex (nextOrder trees o)) where
  curr : Access u (m^31) (rankWidth m)
  next : Access v (m^31) (rankWidth m)
  rank : ∀ i, (curr.binary.path i).run.work ≤ m^39
  boundary : ∀ x : BatchMemory trees,
    let z := queryBoundary trees o curr.binary.path next.binary.path x
    z.value = digits (m+1) (boundaryNumber t o u trees v x).val ∧ z.work ≤ 2*m^39

theorem queryBoundary_spec (trees : ∀ i, EvalTree m L D (t i) B)
    {v : VisitIndex (nextOrder trees o)} (hm : 4 ≤ m)
    (a : pricedAccess m t u) (b : pricedAccess m (nextFamily trees).task v) :
    Nonempty (BankPaths trees o u v) := by
  obtain ⟨c,hr,hc⟩ := a
  obtain ⟨d,_,hd⟩ := b
  refine ⟨⟨c,d,fun i => (hr i).2,?_⟩⟩
  rintro (y|x)
  · obtain ⟨he,hw⟩ := hd ((nextFamily trees).dst.symm y)
    exact ⟨he,hw.trans (by omega)⟩
  · obtain ⟨he,hw⟩ := hc x
    obtain ⟨ha,hb⟩ := plus_spec (m+1) (volume (nextFamily trees).task)
      (outputNumber t o u x).val false
    change (queryOutput m t o c.binary.path x).value = _ at he
    change (queryOutput m t o c.binary.path x).work ≤ _ at hw
    dsimp only [queryBoundary]
    rw [he,ha,hb,Bool.toNat_false,add_zero]
    have ht : 16*m ≤ m^39 := by
      rw [show m^39 = m^38*m from pow_succ m 38]
      exact Nat.mul_le_mul_right _ ((by decide : 16 ≤ 4^38).trans (Nat.pow_le_pow_left hm _))
    exact ⟨rfl,by omega⟩

end QLDPCEncoding.AdditiveFFT
