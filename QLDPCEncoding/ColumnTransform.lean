import QLDPCEncoding.ColumnGather

namespace QLDPCEncoding.InverseListing
open BitListing TailProjection AdditiveFFT

variable {r n d m : ℕ} {G I J K : Type} [Group G]
    (jo : Fin d ≃ J) (layout : J × K ≃ I × G) (e : Finset (Fin m) ≃ K)
    (order : Fin n ≃ I × G) (rows : Fin r ≃ I) (data : Vector (Vector Bit n) r)

def slotOrder (jo : Fin d ≃ J) (m : ℕ) :
    Fin (d*d*2^Fintype.card (Fin m)) ≃ (J × J) × Finset (Fin m) :=
  finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.trans (jo.prodCongr jo)).prodCongr
    (maskIndex (cardOrder (Equiv.refl (Fin m)))).symm)

def sourceAddress (x : (J × J) × Finset (Fin m)) : Fin r × Fin n :=
  let p := layout (x.1.1,e x.2)
  let q := layout (x.1.2,e ∅)
  (rows.symm q.1,order.symm (p.1,p.2*q.2⁻¹))

def regroup (w : ℕ) :=
  gatherBits w data (sourceAddress layout e order rows ∘ slotOrder jo m)

def transform (a : Vector Bit (d*d*2^Fintype.card (Fin m))) :=
  let v := cardOrder (Equiv.refl (Fin m))
  let u := fun i j s => a[(slotOrder jo m).symm ((i,j),s)]
  let t := tables v jo u
  (⟨(fun i j s => t[(jo.symm i).val][(jo.symm j).val].value[maskIndex v sᶜ]),(t.toList.map fun l => (l.toList.map Counted.work).sum).sum⟩ :
    Counted (J → J → Bits (Finset (Fin m))))

def prepare (w : ℕ) : Counted (Option (J → J → Bits (Finset (Fin m)))) := do
  let result ← regroup jo layout e order rows data w
  match result with
  | none => pure none
  | some a => some <$> transform jo a

def prepareBudget (w d m s : ℕ) :=
  gatherBudget w (d*d*2^m) s + d*d*((1+4*m)*2^m)

theorem prepare_spec (w : ℕ) :
    let z := prepare jo layout e order rows data w
    z.value = some (grouped jo layout e order rows data) ∧
    z.work ≤ prepareBudget w d m (r*n) := by
  let request := sourceAddress layout e order rows ∘ slotOrder jo m
  let a := Vector.ofFn fun i => data[(request i).1][(request i).2]
  have he : (regroup jo layout e order rows data w).value = some a :=
    (gatherBits_spec w data request).1
  have hw : (regroup jo layout e order rows data w).work ≤
      gatherBudget w (d*d*2^m) (r*n) := by
    exact (gatherBits_spec w data request).2.trans_eq (by rw [Fintype.card_fin])
  intro z
  unfold z prepare
  simp only [Counted.bind_value,Counted.bind_work,he]
  constructor
  · change some (transform jo a).value = _
    have hu : (fun i j s => a[(slotOrder jo m).symm ((i,j),s)]) =
        fun i j t =>
          let p := layout (i,e t)
          let q := layout (j,e ∅)
          read order data[rows.symm q.1] (p.1,p.2*q.2⁻¹) := by
      funext i j t
      simp [a,request,sourceAddress,read]
    simp only [transform,hu,grouped,tableLookup]
  · apply Nat.add_le_add hw
    let u := fun i j s => a[(slotOrder jo m).symm ((i,j),s)]
    have h := tables_work (cardOrder (Equiv.refl (Fin m))) jo u
    change (transform jo a).work ≤ _
    simpa only [transform,tables,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,
      Function.comp_def,Vector.getElem_ofFn,Fin.eta,Fintype.card_fin,u] using h

end QLDPCEncoding.InverseListing
