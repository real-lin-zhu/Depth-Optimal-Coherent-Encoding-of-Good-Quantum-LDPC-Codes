import QLDPCEncoding.RankCache

namespace QLDPCEncoding.TailEvaluation
open TailProjection AdditiveFFT

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (v : Fin (Fintype.card I) ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I))

/-- Use the same channel headers as rankPool. For the upper product the
two site indices are exchanged, while rank indices stay in place. -/
def rankHeaders :=
  let o := channelOrder jo I
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => rankBlock v x (o i) (o j)
  headers (rows.map fun l => l.map Counted.value)

def entryRead (h : ChannelRows) (flip : Bool) (s : Finset I) (b a : J × Rank I) :=
  let o := channelOrder jo I
  let i := if flip then a.1 else b.1
  let j := if flip then b.1 else a.1
  channelRead v h (o.symm (i,b.2)).val (o.symm (j,a.2)).val s false

def entryValue (flip : Bool) (s : Finset I) (b a : J × Rank I) :=
  let data := rankData v x
  if flip then data a.1 b.1 a.2 b.2 s else data b.1 a.1 a.2 b.2 s

theorem entryRead_spec (flip : Bool) (s : Finset I) (b a : J × Rank I) :
    let z := entryRead v jo (rankHeaders v jo x) flip s b a
    z.value = entryValue v x flip s b a ∧
    z.work ≤ channelBudget (Fintype.card I) (Fintype.card (J × Rank I)) := by
  constructor
  · unfold entryValue
    cases flip
    · exact congrArg (fun f : RankData I J => f b.1 a.1 a.2 b.2 s) (rankPool_spec v jo x).1
    · exact congrArg (fun f : RankData I J => f a.1 b.1 a.2 b.2 s) (rankPool_spec v jo x).1
  · unfold entryRead rankHeaders
    exact (channelRead_spec v _ _ _ _ false).2

abbrev SiteArray (d : ℕ) := Vector (Vector Bit d) d

def siteEntries (h : ChannelRows) (flip : Bool) (s : Finset I) :=
  let o := channelOrder jo I
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => entryRead v jo h flip s (o i) (o j)
  (⟨rows.map (fun row => row.map Counted.value),
    (rows.toList.map fun row => (row.toList.map Counted.work).sum).sum⟩ :
    Counted (SiteArray (Fintype.card (J × Rank I))))

def siteValues (flip : Bool) (s : Finset I) :=
  let o := channelOrder jo I
  Vector.ofFn fun i => Vector.ofFn fun j => entryValue v x flip s (o i) (o j)

theorem siteEntries_spec (flip : Bool) (s : Finset I) :
    let z := siteEntries v jo (rankHeaders v jo x) flip s
    let d := Fintype.card (J × Rank I)
    z.value = siteValues v jo x flip s ∧ z.work ≤ d*d*channelBudget (Fintype.card I) d := by
  intro z d
  constructor
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [z,siteEntries,siteValues,Vector.getElem_map,Vector.getElem_ofFn]
    exact (entryRead_spec v jo x flip s _ _).1
  · simp only [z,siteEntries,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    apply le_trans (b := ∑ _ : Fin d, ∑ _ : Fin d, channelBudget (Fintype.card I) d)
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (entryRead_spec v jo x flip s _ _).2
    · simp [mul_assoc]

def siteStream (h : ChannelRows) (flip : Bool) :
    List (Finset I) → Counted (List (SiteArray (Fintype.card (J × Rank I))))
  | [] => ⟨[],0⟩
  | s::ss =>
    let z := siteEntries v jo h flip s
    let a := siteStream h flip ss
    ⟨z.value::a.value,z.work+a.work⟩

theorem siteStream_spec (flip : Bool) (xs : List (Finset I)) :
    let z := siteStream v jo (rankHeaders v jo x) flip xs
    let d := Fintype.card (J × Rank I)
    z.value = xs.map (siteValues v jo x flip) ∧
    z.work ≤ xs.length*d*d*channelBudget (Fintype.card I) d := by
  induction xs with
  | nil => simp [siteStream]
  | cons s ss ih =>
    obtain ⟨he,hc⟩ := siteEntries_spec v jo x flip s
    simp only [siteStream,he,ih.1,List.map_cons,List.length_cons,Nat.succ_mul ss.length,add_mul]
    exact ⟨trivial,(Nat.add_le_add hc ih.2).trans_eq (add_comm _ _)⟩

end QLDPCEncoding.TailEvaluation
