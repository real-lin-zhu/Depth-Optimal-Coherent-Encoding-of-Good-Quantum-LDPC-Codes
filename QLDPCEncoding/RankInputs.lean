import QLDPCEncoding.NumericConstants
import QLDPCEncoding.RankReads

namespace QLDPCEncoding.TailEvaluation
open TailProjection AdditiveFFT InverseListing

variable {m : ℕ} {J : Type} [Fintype J] (jo : Fin (Fintype.card J) ≃ J)
    (v : Vector Bit (Fintype.card J*Fintype.card J*2^Fintype.card (Fin m)))

/-- The coefficient table is addressed by the complemented mask. Keep
the same rank-selection test as rankBlock after reading the coefficient. -/
def coefficientEntry (h : ChannelRows) (b a : J × Rank (Fin m)) (s : Finset (Fin m)) :=
  let r := channelRead (cardOrder (Equiv.refl (Fin m))) h
    (jo.symm b.1).val (jo.symm a.1).val s true
  (⟨if a.2.val+s.card = b.2.val then r.value else 0,r.work⟩ : Counted Bit)

def blockInputs (h : ChannelRows) (b a : J × Rank (Fin m)) :=
  let u := cardOrder (Equiv.refl (Fin m))
  let bits := Vector.ofFn fun i => coefficientEntry jo h b a ((maskIndex u).symm i)
  (⟨bits.map Counted.value,(bits.toList.map Counted.work).sum⟩ :
    Counted (Vector Bit (2^Fintype.card (Fin m))))

def inputBlock (x : J → J → Bits (Finset (Fin m))) (b a : J × Rank (Fin m)) :=
  let u := cardOrder (Equiv.refl (Fin m))
  Vector.ofFn fun i : Fin (2^Fintype.card (Fin m)) =>
    let s := (maskIndex u).symm i
    if a.2.val+s.card = b.2.val then x b.1 a.1 s else 0

theorem blockInputs_spec (b a : J × Rank (Fin m)) :
    let z := blockInputs jo (headers (numericTables v).value) b a
    z.value = inputBlock (InverseListing.numericTransform jo v).value b a ∧
    z.work ≤ 2^m*channelBudget m (Fintype.card J) := by
  constructor
  · apply Vector.ext
    intro i hi
    simp only [blockInputs,inputBlock,Vector.getElem_map,Vector.getElem_ofFn]
    rfl
  · let u := cardOrder (Equiv.refl (Fin m))
    simp only [blockInputs,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    apply le_trans (b := ∑ _ : Fin (2^Fintype.card (Fin m)),
      channelBudget (Fintype.card (Fin m)) (Fintype.card J))
    · exact Finset.sum_le_sum fun i _ => (channelRead_spec u (numericTables v).value
        (jo.symm b.1) (jo.symm a.1) ((maskIndex u).symm i) true).2
    · simp

def inputPool (m : ℕ) (h : ChannelRows) :=
  let o := channelOrder jo (Fin m)
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => blockInputs jo h (o i) (o j)
  (⟨rows.map (fun row => row.map Counted.value),
    (rows.toList.map fun row => (row.toList.map Counted.work).sum).sum⟩ :
    Counted (Vector (Vector (Vector Bit (2^Fintype.card (Fin m))) (Fintype.card (J × Rank (Fin m))))
      (Fintype.card (J × Rank (Fin m)))))

def inputValues (x : J → J → Bits (Finset (Fin m))) :=
  let o := channelOrder jo (Fin m)
  Vector.ofFn fun i => Vector.ofFn fun j => inputBlock x (o i) (o j)

def inputAllowance (m a : ℕ) :=
  let d := a*(m+1)
  2^m*d*d*channelBudget m a

theorem inputPool_spec :
    let z := inputPool jo m (headers (numericTables v).value)
    z.value = inputValues jo (InverseListing.numericTransform jo v).value ∧
    z.work ≤ inputAllowance m (Fintype.card J) := by
  constructor
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [inputPool,inputValues,Vector.getElem_map,Vector.getElem_ofFn]
    exact (blockInputs_spec jo v _ _).1
  · let d := Fintype.card (J × Rank (Fin m))
    simp only [inputPool,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    apply le_trans (b := ∑ _ : Fin d, ∑ _ : Fin d, 2^m*channelBudget m (Fintype.card J))
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (blockInputs_spec jo v _ _).2
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,d,
        channelCard,channels,inputAllowance]
      exact le_of_eq (by ring)

end QLDPCEncoding.TailEvaluation
