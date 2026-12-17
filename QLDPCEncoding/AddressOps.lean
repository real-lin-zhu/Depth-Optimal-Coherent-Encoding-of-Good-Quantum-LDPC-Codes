import QLDPCEncoding.SeedIndex

namespace QLDPCEncoding

/-- The finite operations used by the table generator. A decoding map
and its correctness proof are separate from the executable data. -/
structure AddressOps (X : Type) where
  unit : X
  mul : X → X → X
  inv : X → X

structure AddressOps.Models {X H : Type} [Group H] (o : AddressOps X) (e : X ≃ H) : Prop where
  unit : e o.unit = 1
  mul : ∀ x y, e (o.mul x y) = e x * e y
  inv : ∀ x, e (o.inv x) = (e x)⁻¹

namespace FreeSeed.Arithmetic
open ExpandingTowerLevel

def offset {n : ℕ} (hn : 0 < n) (i : ℕ) : Fin n :=
  if h : i < n then ⟨i,h⟩ else ⟨0,hn⟩

theorem offset_val {n : ℕ} (hn : 0 < n) (i : Fin n) : offset hn i.val = i := by
  simp [offset,i.isLt]

def seedOps (xs : List Record) (rows : List (List ℕ)) (hn : 0 < xs.length) (idRecord : Record) :
    AddressOps (Fin xs.length) :=
  let e := (locate idRecord xs).value
  ⟨offset hn e,fun i j => offset hn (indexProduct rows i.val j.val),
    fun i => (indexInverse rows e i).getD i⟩

def seedLabel (xs : List Record) (hn : 0 < xs.length) (s : ℕ) (f : Fixed) : Fin xs.length :=
  offset hn (locate (record s f).value xs).value

theorem seedOps_spec {s : ℕ} {xs : List Record} {rows : List (List ℕ)}
    (hn : xs.Nodup) (ha : ∀ x, x ∈ xs ↔ ∃ g : seed s, code g = x)
    (ht : TableSpec s xs rows) (hp : 0 < xs.length) :
    ∃ e : Fin xs.length ≃ seed s,
      (seedOps xs rows hp (record s (support 1)).value).Models e ∧
      ∀ g : Γ, e (seedLabel xs hp s (support g.val.val)) = project s g := by
  obtain ⟨e,hv,hm⟩ := index_spec hn ha ht
  refine ⟨e,?_,?_⟩
  · rw [record_value]
    constructor
    · change e (offset hp (locate _ xs).value) = 1
      rw [← code_one,index_locate hn e hv,offset_val,Equiv.apply_symm_apply]
    · intro i j
      change e (offset hp (indexProduct rows i.val j.val)) = _
      rw [hm,offset_val,Equiv.apply_symm_apply]
    · intro i
      dsimp only [seedOps]
      rw [inverse_spec hn e hv hm,Option.getD_some,Equiv.apply_symm_apply]
  · intro g
    rw [seedLabel,record_value,← code_project,index_locate hn e hv,offset_val,Equiv.apply_symm_apply]

/-- The generated seed table and its integer operations at one level. -/
theorem fromLevel_ops {I : Type} {r : ℕ} (u : I → Γ) (order : Fin r ≃ I)
    (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ) (t : ℕ) :
    let gs := (List.finRange r).map (fun i => support (u (order i)).val.val)
    let m := t+2
    let n := Fintype.card (seed m)
    let h := Nat.log 2 n + 2
    ∃ z, fromLevel gs (support 1) t = some z ∧
      z.work ≤ (r+1)*(9*h*(dataWidth gs (support 1)*(h+2)+1)) +
        (n*stepBudget n r + tableBudget n) ∧
      ∃ (hp : 0 < z.value.1.length) (e : Fin z.value.1.length ≃ seed m),
        (seedOps z.value.1 z.value.2 hp (record m (support 1)).value).Models e ∧
        ∀ i, e (seedLabel z.value.1 hp m (support (u i).val.val)) = project m (u i) := by
  intro gs m n h
  obtain ⟨z,hz,hn,ha,hl,ht,hw⟩ := fromLevel_spec u order inv hi hk hd t
  have hp : 0 < z.value.1.length := hl.symm ▸ Fintype.card_pos
  obtain ⟨e,ho,hg⟩ := seedOps_spec hn ha ht hp
  exact ⟨z,hz,hw,hp,e,ho,fun i => hg (u i)⟩

end FreeSeed.Arithmetic
end QLDPCEncoding
