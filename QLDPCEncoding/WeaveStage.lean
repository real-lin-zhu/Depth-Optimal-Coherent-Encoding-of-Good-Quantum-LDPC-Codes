import QLDPCEncoding.MergeTree
import QLDPCEncoding.PassPlan
import QLDPCEncoding.RestoreBudget

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open EvalTree FastLine.NumericRows
variable {K : Type} [DecidableEq K] {t : K → Task} (o : VisitOrder K) (u : VisitIndex o)
    (W : ∀ i, CompiledTree (t i)) (L B w : ℕ)

def stage :=
  let f := u.cache fun i => build L w (W i) B
  let z := weave o (fun i => (f i).value.1.2) (downDepth L B) w
  let p : PreparePass (FamilyIn t) (Σ i, (W i).preBank.index.carrier) :=
    ⟨Σ i, (f i).value.1.1,z.value⟩
  (⟨(p,fun i => (f i).value.2),z.work+(o.items.map fun i => (f i).work).sum⟩ :
    Counted (PreparePass (FamilyIn t) (Σ i, (W i).preBank.index.carrier) ×
      (∀ i, ReturnPass (t i).Out (W i).postBank.index.carrier)))

theorem stage_eq :
    (stage o u W L B w).value =
      (parallelPrepare o (u.cache fun i => (W i).cachedPrepare L B) (downDepth L B),
       u.cache fun i => (W i).cachedReturn L B) := by
  unfold stage
  erw [u.cache_eq (fun i => build L w (W i) B),
    u.cache_eq (fun i => (W i).cachedPrepare L B),u.cache_eq (fun i => (W i).cachedReturn L B)]
  simp only [weave_eq]
  have hp : (fun i => (build L w (W i) B).value.1) = (fun i => (W i).cachedPrepare L B) :=
    funext fun i => congrArg Prod.fst (build_eq L w (W i) B)
  have hr : (fun i => (build L w (W i) B).value.2) = (fun i => (W i).cachedReturn L B) :=
    funext fun i => congrArg Prod.snd (build_eq L w (W i) B)
  exact Prod.ext (congrArg (fun f => parallelPrepare o f (downDepth L B)) hp) hr

theorem stage_work (hb : 1 ≤ B) :
    (stage o u W L B w).work ≤ downDepth L B * recordPrice w +
      (o.items.map fun i => (W i).passWork L B B).sum*(9*recordPrice w) := by
  let f := fun i => build L w (W i) B
  let g := fun i => (f i).value.1.2
  have hx (xs : List K) :
      (xs.map fun i => (f i).work).sum +
        (xs.map fun i => quota (downDepth L B) (g i).layers).sum*recordPrice w ≤
      (xs.map fun i => (W i).passWork L B B).sum*(9*recordPrice w) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      rw [add_add_add_comm]
      apply Nat.add_le_add _ ih
      rw [← mul_assoc,mul_comm _ 9]
      apply le_trans _ (build_work L w B hb (W i) B le_rfl)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  unfold stage
  erw [u.cache_eq f]
  apply (Nat.add_le_add_right (weave_work o g (downDepth L B) w) _).trans
  rw [add_mul,add_assoc,add_comm _ (o.items.map fun i => (f i).work).sum]
  exact Nat.add_le_add_left (hx o.items) _

variable {m : ℕ}

theorem stage_budget (hm : 4 ≤ m) (hl : L ≤ m) (hb : 1 ≤ B) (hB : B ≤ m)
    (a : K → ℕ) (ha : ∀ i, a i ≤ assembly L (W i)*recordPrice (bankWidth m)) :
    (stage o u W L B (bankWidth m)).work + (o.items.map a).sum ≤ m^39 +
      (o.items.map fun i => (W i).passWork L B B).sum*m^39 := by
  have hd : downDepth L B ≤ m^19 := by
    unfold downDepth
    calc
      _ ≤ m*(12*(10*m+1)+12) := by gcongr
      _ ≤ 144*m^2 := by nlinarith
      _ ≤ m^17*m^2 := Nat.mul_le_mul_right _
        ((show 144 ≤ 4^17 by decide).trans (Nat.pow_le_pow_left hm _))
      _ = _ := (pow_add m 17 2).symm
  have hp := restorePrice_le hm
  let p := recordPrice (bankWidth m)
  let f := fun i => (W i).passWork L B B
  have hs (xs : List K) : (xs.map a).sum ≤ (xs.map f).sum*((classAccess L+48)*p) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_mul]
      apply Nat.add_le_add _ ih
      rw [← mul_assoc,mul_comm (f i)]
      exact (ha i).trans (Nat.mul_le_mul_right _ (assembly_le _ _ _ _ hb))
  have hc : 9+(classAccess L+48) ≤ m^19 := by
    have hx := classAccess_le hl hm
    have hq : 1 ≤ m^16 := Nat.one_le_pow _ _ (by omega)
    have hh := Nat.mul_le_mul_right (m^16) (Nat.pow_le_pow_left hm 3)
    rw [← pow_add,show 3+16=19 from rfl] at hh
    omega
  apply (Nat.add_le_add (stage_work o u W L B (bankWidth m) hb) (hs o.items)).trans
  change _ + (o.items.map f).sum*(9*p) + (o.items.map f).sum*((classAccess L+48)*p) ≤ _
  rw [add_assoc,← mul_add,← add_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul hd hp).trans_eq (pow_add m 19 20).symm)
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul hc hp).trans_eq (pow_add m 19 20).symm))

end QLDPCEncoding.AdditiveFFT.LayerStream
