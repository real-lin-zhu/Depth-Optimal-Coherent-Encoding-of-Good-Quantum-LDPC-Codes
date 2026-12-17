import QLDPCEncoding.IndexedSweep
import QLDPCEncoding.ColumnTransform

namespace QLDPCEncoding.InverseListing
open TailEvaluation TailProjection AdditiveFFT

variable {d m : ℕ} {J : Type} (jo : Fin d ≃ J)

/-- Blocks are consecutive in the output of the sorted gather.
Reverse each input block by its integer offset before the sweep. -/
def numericBlock (a : Vector Bit (d*d*2^m)) (i j : Fin d) := do
  let row := finProdFinEquiv (i,j)
  let v := Vector.ofFn fun k : Fin (2^m) => a[finProdFinEquiv (row,k.rev)]
  let z ← indexedPass m v
  (⟨z,2^m*(4*(m+2*Nat.clog 2 d)+6)⟩ : Counted _)

def blockCost (d m : ℕ) :=
  m*(1+(m+1)+2^m*(8*m+9))+m*2^m*(8*m+10)+(1+2^m*(4*m+3))+2^m*(4*(m+2*Nat.clog 2 d)+6)

theorem numericBlock_spec (a : Vector Bit (d*d*2^Fintype.card (Fin m))) (i j : Fin d) :
    let v := cardOrder (Equiv.refl (Fin m))
    let f := fun s => a[(slotOrder jo m).symm ((jo i,jo j),s)]
    let z := numericBlock a i j
    (∀ k : Fin (2^Fintype.card (Fin m)), z.value.map (fun t => t.get (Fintype.card (Fin m)) k.val) =
      some (cacheTable v f).value[k.val]) ∧ z.work ≤ blockCost d m := by
  intro v f z
  let row := finProdFinEquiv (i,j)
  have he (k : Fin (2^Fintype.card (Fin m))) :
      f ((maskIndex v).symm k.rev) = a[finProdFinEquiv (row,k.rev)] := by
    have h : (slotOrder jo m).symm ((jo i,jo j),(maskIndex v).symm k.rev) =
        finProdFinEquiv (row,k.rev) := by
      simp [slotOrder,Equiv.prodCongr,row,v]
    exact congrArg (fun t : Fin (d*d*2^Fintype.card (Fin m)) => a[t]) h
  have h := numericPass_reversed v f
  simp only [he] at h
  have hb := (indexedPass_spec _ (Vector.ofFn fun k : Fin (2^Fintype.card (Fin m)) =>
      a[finProdFinEquiv (row,k.rev)])).2
  refine ⟨fun k => indexedPass_hit h.1 k,
    (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right h.2 _)) _).trans_eq ?_⟩
  unfold blockCost
  dsimp only
  rw [Fintype.card_fin]

theorem blockCost_bound (d m : ℕ) (hd : d ≤ m*m) :
    blockCost d m ≤ 2^m*(50*(1+m)^2) := by
  have hl : Nat.clog 2 d ≤ 2*m := by
    apply Nat.clog_le_of_le_pow
    rw [two_mul,pow_add]
    exact hd.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  have hp : 1 ≤ 2^m := Nat.one_le_two_pow
  unfold blockCost
  calc
    _ ≤ m*(2^m*(1+(m+1))+2^m*(8*m+9))+m*2^m*(8*m+10)+(1+2^m*(4*m+3))+2^m*(4*(m+2*(2*m))+6) := by
      have h : 1+(m+1) ≤ 2^m*(1+(m+1)) := Nat.le_mul_of_pos_left _ hp
      gcongr
    _ ≤ _ := by ring_nf; omega

def numericTables (a : Vector Bit (d*d*2^m)) :=
  let t := Vector.ofFn fun i => Vector.ofFn fun j => numericBlock a i j
  (⟨t.map fun l => l.map Counted.value,
    (t.toList.map fun l => (l.toList.map Counted.work).sum).sum⟩ :
    Counted (Vector (Vector (Option BitStore) d) d))

include jo in
theorem numericTables_work (a : Vector Bit (d*d*2^Fintype.card (Fin m))) :
    (numericTables a).work ≤ d*d*blockCost d m := by
  have h := fun i j => (numericBlock_spec jo a i j).2
  simp only [numericTables,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  apply le_trans (b := ∑ _ : Fin d, ∑ _ : Fin d, blockCost d m)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  · simp [mul_assoc]

theorem numericTables_lookup (a : Vector Bit (d*d*2^Fintype.card (Fin m))) (i j : J)
    (s : Finset (Fin m)) :
    let addr := maskIndex (cardOrder (Equiv.refl (Fin m))) s
    let t := (numericTables a).value[(jo.symm i).val][(jo.symm j).val]
    t.map (fun v => v.get (Fintype.card (Fin m)) addr.rev.val) = some ((transform jo a).value i j s) := by
  intro addr t
  have h := (numericBlock_spec jo a (jo.symm i) (jo.symm j)).1 addr.rev
  simpa only [t,addr,numericTables,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta,
    Equiv.apply_symm_apply,transform,tables,maskIndex_compl] using! h

end QLDPCEncoding.InverseListing
