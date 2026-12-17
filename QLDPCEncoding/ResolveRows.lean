import QLDPCEncoding.IndexedLookup
import QLDPCEncoding.LayerBlock

namespace QLDPCEncoding.BitListing

variable {X Y : Type}

def refill : List ℕ → List Y → List (List Y)
  | [], _ => []
  | n::ns, ys => ys.take n :: refill ns (ys.drop n)

theorem refill_map (rows : List (List X)) (f : X → Y) :
    refill (rows.map List.length) (rows.flatten.map f) = rows.map (List.map f) := by
  induction rows with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.flatten_cons,List.map_append,refill]
    have h := List.length_map (f := f) (as := l)
    rw [← h,List.take_append_length,List.drop_append_length,ih]

def resolveRows (w : ℕ) (key : X → ℕ) (sources : List (Y × ℕ))
    (rows : List (List (X × X))) : Counted (Option (List (List (Y × Y)))) := do
  let flat := rows.flatten
  let cs ← fetch w (flat.map fun p => key p.1) sources
  let ts ← fetch w (flat.map fun p => key p.2) sources
  let result := (Option.map₂ List.zip cs ts).map (refill (rows.map List.length))
  (⟨result,(flat.length+rows.length)*(10*w+10)⟩ : Counted _)

def resolveBudget (w gates depth wires : ℕ) :=
  2*fetchBudget w (gates+wires) + (gates+depth)*(10*w+10)

theorem resolveRows_spec (w : ℕ) (key : X → ℕ) (sources : List (Y × ℕ))
    (rows : List (List (X × X))) (f : ℕ → Y)
    (hs : ∀ y ∈ sources, y.1 = f y.2)
    (hit : ∀ p ∈ rows.flatten, (f (key p.1),key p.1) ∈ sources ∧
      (f (key p.2),key p.2) ∈ sources) :
    (resolveRows w key sources rows).value = some (rows.map
      (List.map fun p => (f (key p.1),f (key p.2)))) ∧
    (resolveRows w key sources rows).work ≤
      resolveBudget w rows.flatten.length rows.length sources.length := by
  obtain ⟨c,hc⟩ := fetch_spec w f (rows.flatten.map fun p => key p.1) sources hs (by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    exact (hit p hp).1)
  obtain ⟨t,ht⟩ := fetch_spec w f (rows.flatten.map fun p => key p.2) sources hs (by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    exact (hit p hp).2)
  rw [List.length_map] at hc ht
  simp only [resolveRows,Counted.bind_value,Counted.bind_work,c,t]
  constructor
  · have hz (ps : List (X × X)) :
        ((ps.map fun p => key p.1).map f).zip ((ps.map fun p => key p.2).map f) =
        ps.map fun p => (f (key p.1),f (key p.2)) := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons,List.zip_cons_cons,ih]
    change some (refill _ (List.zip _ _)) = _
    rw [hz,refill_map]
  · unfold resolveBudget
    omega

end QLDPCEncoding.BitListing
