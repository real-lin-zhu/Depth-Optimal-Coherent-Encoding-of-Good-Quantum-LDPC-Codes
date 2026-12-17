import QLDPCEncoding.TranslationBatch

namespace QLDPCEncoding.InverseListing
open AddressOps.Edge BinaryKernelElimination

variable {r n d m : ℕ} {I G J : Type} [Group G]
    (jo : Fin d ≃ J) (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (a : Arithmetic G) (place : J → Finset (Fin m) → Counted (I × G))

def requestAt (x : (J × J) × Finset (Fin m)) : Counted (Fin r × Fin n) := do
  let p ← place x.1.1 x.2
  let q ← place x.1.2 ∅
  let y ← a.inv q.2
  let z ← a.mul p.2 y
  (⟨(rows.symm q.1,order.symm (p.1,z)),4⟩ : Counted _)

def requests :=
  let calls := Vector.ofFn (requestAt order rows a place ∘ slotOrder jo m)
  (⟨calls.map Counted.value,(calls.toList.map Counted.work).sum⟩ :
    Counted (Vector (Fin r × Fin n) (d*d*2^Fintype.card (Fin m))))

variable {K : Type} (layout : J × K ≃ I × G) (e : Finset (Fin m) ≃ K)
  (h : ∀ j s, (place j s).value = layout (j,e s) ∧ (place j s).work ≤ a.limit+2)

include h in
theorem requests_spec :
    let z := requests jo order rows a place
    (fun i => z.value[i]) = sourceAddress layout e order rows ∘ slotOrder jo m ∧
    z.work ≤ d*d*2^m*(4*a.limit+8) := by
  intro z
  constructor
  · funext i
    simp [z,requests,requestAt,sourceAddress,(h _ _).1,(a.product _ _).1,(a.inverse _).1]
  · let f := requestAt order rows a place ∘ slotOrder jo m
    have hs := Counted.scan_work_le (List.finRange _) f (4*a.limit+8) (by
      intro i _
      let x := slotOrder jo m i
      have hp := (h x.1.1 x.2).2
      have hq := (h x.1.2 ∅).2
      have hi := (a.inverse (place x.1.2 ∅).value.2).2
      have hm := (a.product (place x.1.1 x.2).value.2
        (a.inv (place x.1.2 ∅).value.2).value).2
      change (requestAt order rows a place x).work ≤ _
      simp only [requestAt,Counted.bind_work]
      omega)
    rw [Counted.scan_work,List.length_finRange] at hs
    apply Nat.le_trans _ (show d*d*2^Fintype.card (Fin m)*(4*a.limit+8) ≤
      d*d*2^m*(4*a.limit+8) by rw [Fintype.card_fin])
    simpa [z,requests,Vector.toList_ofFn,List.finRange,List.map_ofFn,Function.comp_def,f] using hs

def placed {X : Type} (z : X) [Group (Binary m × X)]
    (arith : Arithmetic (Binary m × X)) (j : I × X) (s : Finset (Fin m)) :
    Counted (I × (Binary m × X)) := do
  let p ← arith.mul (1,j.2) (maskOrder m s,z)
  (⟨(j.1,p),2⟩ : Counted _)

theorem placed_spec {X A : Type} (o : AddressOps X) (edges : Fin n ≃ A × X)
    (T : State n) (legal : o.Lawful) (b : (binaryOps o edges T).Lawful) :
    letI := (binaryOps o edges T).group b
    ∀ (arith : Arithmetic (Binary T.size × X)) (j : I × X) s,
      (placed o.unit arith j s).value =
        AddressOps.Edge.layout o edges T legal b I (j,maskOrder T.size s) ∧
      (placed o.unit arith j s).work ≤ arith.limit+2 := by
  let _ := (binaryOps o edges T).group b
  intro arith j s
  simp only [placed,Counted.bind_value,Counted.bind_work,(arith.product _ _).1]
  exact ⟨rfl,Nat.add_le_add_right (arith.product _ _).2 _⟩

end QLDPCEncoding.InverseListing
