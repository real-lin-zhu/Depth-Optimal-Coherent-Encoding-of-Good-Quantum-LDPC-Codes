import QLDPCEncoding.BinaryEndpoints

namespace QLDPCEncoding.AdditiveFFT
open TailEvaluation FastLine LabelQuery

variable {m : ℕ} {E : Finset (Finset (Fin m))} {X : Type} {x : WireOrder X}
    (u : LabelQuery (padded (supportOrder (Equiv.refl _) E)) x)

/-- Table keys first, followed by requests in control/target order.
The extra bit distinguishes the last mask from the dummy record. -/
def supportWords (ls : List (List (CNOT X))) :=
  let xs := supportOrder (Equiv.refl _) E
  Counted.scan ((padded xs).items ++ (endpoints ls).map u.name) (supportWord (Equiv.refl _))

def supportNumbers (ls : List (List (CNOT X))) :=
  let xs := supportOrder (Equiv.refl _) E
  let key := paddedKey (EvaluationLayers.support (Equiv.refl _) E).code
  ((supportKeys (Equiv.refl _) xs).value.map Nat.succ ++ [0]) ++
    ((endpoints ls).map u.name).map key

theorem supportWords_spec (ls : List (List (CNOT X))) :
    (supportWords u ls).value = (supportNumbers u ls).map (digits (m+1)) ∧
    ∀ i ∈ supportNumbers u ls, i < 2^(m+1) := by
  let xs := supportOrder (Equiv.refl _) E
  let key := paddedKey (EvaluationLayers.support (Equiv.refl _) E).code
  have hn : supportNumbers u ls = ((padded xs).items ++ (endpoints ls).map u.name).map key := by
    dsimp only [supportNumbers]
    rw [(supportKeys_spec _ _).1,WireOrder.scan_keys,List.map_append]
    rw [show (padded xs).items.map key = _ from padded_keys (o := xs) (EvaluationLayers.support (Equiv.refl _) E).code]
    rfl
  rw [hn]
  constructor
  · unfold supportWords
    rw [Counted.scan_value,List.map_map]
    exact List.map_congr_left fun i _ => (supportWord_spec (Equiv.refl _) i).2.1
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact (supportWord_spec (Equiv.refl _) j).1

theorem cutoffCost_lower (m : ℕ) : 2^m*(1+m)^2 ≤ cutoffCost m := by
  have he : ((bitMasks m).value.map fun _ => m*(m+1)+2*m+2).sum =
      2^m*(m*(m+1)+2*m+2) := by
    rw [List.map_const',List.sum_replicate_nat,(bitMasks_spec m).1,List.length_map,List.length_range]
  unfold cutoffCost maskScan
  rw [Counted.bind_work,Counted.scan_work]
  simp only [Suffix.maskFromBits,he]
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem supportWords_work (w : ℕ) (hw : m ≤ w) (ls : List (List (CNOT X))) :
    (supportWords u ls).work ≤ 16*cutoffCost m +
      (paddedPass (Equiv.refl _) (supportOrder (Equiv.refl _) E) u w ls).work := by
  let xs := supportOrder (Equiv.refl _) E
  have ht := Counted.scan_work_le ((padded xs).items ++ (endpoints ls).map u.name)
    (supportWord (Equiv.refl _)) (8*(1+m)^2) (fun i _ => (supportWord_spec _ i).2.2)
  have hl : xs.items.length = E.card := (WireOrder.labels xs).length.trans (Fintype.card_coe E)
  simp only [List.length_append,padded,List.length_map,List.length_cons,List.length_nil,hl,add_mul] at ht
  apply ht.trans
  apply Nat.add_le_add
  · have ha : E.card ≤ 2^m := by simpa using Finset.card_le_univ E
    have hp : 1 ≤ 2^m := Nat.one_le_two_pow
    apply le_trans _ (Nat.mul_le_mul_left 16 (cutoffCost_lower m))
    nlinarith only [Nat.mul_le_mul_right ((1+m)^2) ha,Nat.mul_le_mul_right ((1+m)^2) hp]
  · simp only [paddedPass,Counted.bind_work,paddedPass.returnWithCost,finish,records,List.length_map]
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_left _ _)
    gcongr; omega

end QLDPCEncoding.AdditiveFFT
