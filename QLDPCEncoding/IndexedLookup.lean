import QLDPCEncoding.WireJoin

namespace QLDPCEncoding.BitListing
variable {β : Type}

/-- First sort by source key, then restore the original request order. -/
def fetch (w : ℕ) (keys : List ℕ) (sources : List (β × ℕ)) : Counted (Option (List β)) := do
  let rows ← route w (keys.zipIdx.map Prod.swap) sources
  match rows with
  | none => return none
  | some rs =>
    let xs ← sortRecords keyLE w (rs.map Prod.swap)
    (⟨some (xs.map Prod.fst),keys.length*(4*w+4)⟩ : Counted _)

def fetchBudget (w m : ℕ) := m*((10*Nat.clog 2 m+10)*(w+1))

theorem fetch_spec (w : ℕ) (f : ℕ → β) (ks : List ℕ) (ys : List (β × ℕ))
    (hs : ∀ y ∈ ys, y.1 = f y.2)
    (hit : ∀ k ∈ ks, (f k,k) ∈ ys) :
    (fetch w ks ys).value = some (ks.map f) ∧
    (fetch w ks ys).work ≤ fetchBudget w (ks.length+ys.length) := by
  obtain ⟨⟨rs,he,hp⟩,hb⟩ := route_spec w f (ks.zipIdx.map Prod.swap) ys hs (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    apply hit
    rw [← List.zipIdx_map_fst 0 ks]
    exact List.mem_map_of_mem hy)
  have perm : (rs.map Prod.swap).Perm (ks.map f).zipIdx := by
    rw [List.zipIdx_map]
    rw [show Prod.map f (id : ℕ → ℕ) = fun x => (f x.1,x.2) by funext x; cases x; rfl]
    simpa only [List.map_map,Function.comp_def,Prod.swap] using hp.map Prod.swap
  obtain ⟨e,h⟩ := restore w _ _ perm
  simp only [List.length_map,List.length_zipIdx] at hb h
  rw [fetch,Counted.bind_value,Counted.bind_work,he]
  dsimp only
  rw [Counted.bind_value,Counted.bind_work,e,List.zipIdx_map_fst]
  refine ⟨rfl,(Nat.add_le_add hb (Nat.add_le_add_right h _)).trans ?_⟩
  let m := ks.length+ys.length
  have hl : ks.length ≤ m := Nat.le_add_right _ _
  have hc : Nat.clog 2 ks.length ≤ Nat.clog 2 m :=
    Nat.clog_le_of_le_pow (hl.trans (Nat.le_pow_clog (by decide) m))
  calc
    _ ≤ m*((5*Nat.clog 2 m+5)*(w+1)) +
        (m*((5*Nat.clog 2 m+1)*(w+1)) + m*(4*w+4)) := by dsimp only; gcongr
    _ = _ := by unfold fetchBudget m; ring

end QLDPCEncoding.BitListing
