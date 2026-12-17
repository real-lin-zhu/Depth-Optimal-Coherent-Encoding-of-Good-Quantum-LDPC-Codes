import QLDPCEncoding.ZetaBranches
import QLDPCEncoding.SiteCache
import QLDPCEncoding.MaskPath

namespace QLDPCEncoding.TailEvaluation
open TailProjection AdditiveFFT

abbrev RankData (I J : Type) [Fintype I] := J → J → Rank I → Rank I → Bits (Finset I)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (v : Fin (Fintype.card I) ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I))

def rankData : RankData I J := fun i j => rankTable v (x i j)

def rankBlock (b a : J × Rank I) :=
  let m := Fintype.card I
  let data := Vector.ofFn fun i : Fin (2^m) =>
    let s := (maskIndex v).symm i
    if a.2.val + s.card = b.2.val then x b.1 a.1 s else 0
  let t := indexedPass m data
  (⟨t.value,t.work+2^m*(8*(m+1)^2)⟩ : Counted _)

omit [Fintype J] in
theorem rankBlock_spec (b a : J × Rank I) :
    let z := rankBlock v x b a
    let m := Fintype.card I
    (∀ s, z.value.map (fun y => y.get (Fintype.card I) (maskIndex v s).val) = some (rankData v x b.1 a.1 a.2 b.2 s)) ∧
    z.work ≤ 2^m*(50*(1+m)^2) := by
  let f := fun s : Finset I => if a.2.val + s.card = b.2.val then x b.1 a.1 s else 0
  let u := fun s : Finset I => f sᶜ
  obtain ⟨he,hw⟩ := numericPass_spec v u
  simp only [u,compl_compl] at he hw
  intro z m
  constructor
  · intro s
    apply (indexedPass_hit he (maskIndex v s)).trans
    have h := (cacheTable_spec v (fun s => f sᶜ)).1 sᶜ
    simp only [readTable,compl_compl] at h
    exact congrArg some h
  · have hb := (indexedPass_spec m (Vector.ofFn fun i => f ((maskIndex v).symm i))).2
    apply (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right hw _)) _).trans
    have hp : 1 ≤ 2^m := Nat.one_le_two_pow
    change m*(1+(m+1)+2^m*(8*m+9))+m*2^m*(8*m+10)+(1+2^m*(4*m+3))+2^m*(8*(m+1)^2) ≤ _
    calc
      _ ≤ m*(2^m*(1+(m+1))+2^m*(8*m+9))+m*2^m*(8*m+10)+(1+2^m*(4*m+3))+2^m*(8*(m+1)^2) := by
        have h : 1+(m+1) ≤ 2^m*(1+(m+1)) := Nat.le_mul_of_pos_left _ hp
        gcongr
      _ ≤ _ := by ring_nf; omega

/-- Store one transformed tree per ordered channel pair. The upper
product reverses the two matrix indices but retains the rank indices. -/
def rankPool : Counted (RankData I J) :=
  let o := channelOrder jo I
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => rankBlock v x (o i) (o j)
  let data := headers (rows.map fun l => l.map Counted.value)
  let lookup : RankData I J := fun i j a b s =>
    (channelRead v data (o.symm (i,b)).val (o.symm (j,a)).val s false).value
  ⟨lookup,(rows.toList.map fun l => (l.toList.map Counted.work).sum).sum⟩

def rankBudget (m d : ℕ) := d*d*(2^m*(50*(1+m)^2))

theorem rankPool_spec :
    (rankPool v jo x).value = rankData v x ∧
    (rankPool v jo x).work ≤ rankBudget (Fintype.card I) (channels J I) := by
  constructor
  · funext i j a b s
    let o := channelOrder jo I
    let rows := Vector.ofFn fun i => Vector.ofFn fun j => rankBlock v x (o i) (o j)
    apply (channelRead_spec v (rows.map fun l => l.map Counted.value)
      (o.symm (i,b)) (o.symm (j,a)) s false).1.trans
    simp only [Bool.false_eq_true,if_false,rows,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta,Equiv.apply_symm_apply,
      (rankBlock_spec v x _ _).1 s,Option.getD_some]
  · let c := Fintype.card (J × Rank I)
    let m := Fintype.card I
    simp only [rankPool,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    apply le_trans (b := ∑ _ : Fin c, ∑ _ : Fin c, 2^m*(50*(1+m)^2))
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (rankBlock_spec v x _ _).2
    · simp [rankBudget,c,channels,m,mul_assoc]

end QLDPCEncoding.TailEvaluation


namespace QLDPCEncoding.TailProjection
open TailEvaluation AdditiveFFT
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (h : ClosedBelow E)
    (v : Fin (Fintype.card I) ≃ I) (o : VisitOrder E) (j : Fin (Fintype.card J) ≃ J)

set_option synthInstance.maxSize 8192

def productFrom (data : RankData I J) {p : ℕ} (hp : channels J I ≤ 2^p) :=
  let r := channelOrder j I
  let t := pairOrder E o j
  let e := slot E J
  let z := cachedSites E o r (fun s b a => data b.1 a.1 a.2 b.2 s.val) ((channelCard J I).le.trans hp)
  rankRows E t e (CNOT.embedLayers (CleanAddition.padPlacement e) (copyRows t))
    (scanParallel E h (WireOrder.numbered r).toVisitOrder (WireOrder.numbered v).toVisitOrder o).value
    z.value

theorem productFrom_eq (x : J → J → Bits (Finset I)) {p : ℕ} (hp : channels J I ≤ 2^p) :
    productFrom E h v o j (rankData v x) hp = productRows E h v o j x hp := by
  unfold productFrom
  dsimp only
  rw [scanParallel_eq]
  erw [cachedSites_eq E o (channelOrder j I) (rankMatrix E v x) ((channelCard J I).le.trans hp)]
  rfl

def highFrom (data : RankData I J) {p : ℕ} (hp : channels J I ≤ 2^p) (hd : ClosedBelow (dual E)) :=
  let u := (Equiv.refl J).prodCongr (flip E)
  let d := dualOrder E o
  let a := productFrom (dual E) hd v d j (fun i j => data j i) hp
  let b := pairOrder (dual E) d j
  CNOT.embedLayers (u.sumCongr (u.sumCongr (Equiv.refl (HighWork E J p)))).toEmbedding
    (BorrowedReadout.transposeRows b b a)

theorem highFrom_eq (x : J → J → Bits (Finset I)) {p : ℕ} (hp : channels J I ≤ 2^p)
    (hd : ClosedBelow (dual E)) :
    highFrom E v o j (rankData v x) hp hd = highRows E v o j x hp hd := by
  unfold highFrom
  dsimp only
  erw [productFrom_eq (dual E) hd v (dualOrder E o) j (fun i j => x j i) hp]
  rfl

end QLDPCEncoding.TailProjection
