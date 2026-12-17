import QLDPCEncoding.SeedArithmetic
import QLDPCEncoding.SeedEnumeration

namespace QLDPCEncoding.FreeSeed.Arithmetic
open SeedEnumeration ExpandingTowerLevel

def expand (s : ℕ) (v xs : List (List Bit)) :=
  (xs ++ xs.flatMap (fun x => v.map (packedProduct s x))).dedup

/-- No order bound or quotient oracle is passed to the search. -/
def search (s : ℕ) (v xs : List (List Bit)) : Option (List (List Bit)) :=
  let ys := expand s v xs
  if xs.toFinset = ys.toFinset then some xs else search s v ys
partial_fixpoint

noncomputable section
variable {s : ℕ}

def representative (g : seed s) : Mat :=
  Classical.choose ((Ideal.Quotient.mk_surjective (I := J s)) (rep s g))

theorem representative_eq (g : seed s) : proj s (representative g) = rep s g :=
  Classical.choose_spec ((Ideal.Quotient.mk_surjective (I := J s)) (rep s g))

def code (g : seed s) := pack s (coefficients (representative g))

theorem code_injective : Function.Injective (code (s := s)) := by
  intro g h he
  apply faithful s
  rw [← representative_eq g,← representative_eq h]
  exact (pack_equal s _ _).mp he

theorem code_product (g h : seed s) :
    packedProduct s (code g) (code h) = code (g*h) := by
  unfold code
  rw [product_correct,pack_equal,map_mul,representative_eq,representative_eq,representative_eq,map_mul]

theorem code_one : code (1 : seed s) = pack s (coefficients 1) := by
  unfold code
  rw [pack_equal,representative_eq,map_one,map_one]

theorem code_project (g : Γ) :
    code (project s g) = pack s (coefficients g.val.val) := by
  unfold code
  rw [pack_equal,representative_eq]
  rfl

variable [DecidableEq (seed s)]

theorem expand_correct (v xs : List (seed s)) :
    expand s (v.map code) (xs.map code) = (step v xs).map code := by
  unfold expand step
  rw [← List.dedup_map_of_injective code_injective,List.map_append,List.map_flatMap,
    List.flatMap_map]
  simp [Function.comp_def,code_product]

private theorem map_set (xs : List (seed s)) :
    (xs.map code).toFinset = xs.toFinset.image code := by
  ext x
  simp

theorem search_correct (v xs : List (seed s)) :
    search s (v.map code) (xs.map code) = some ((enumerate v xs).value.map code) := by
  rw [search,enumerate]
  simp only [expand_correct]
  by_cases h : xs.toFinset = (step v xs).toFinset
  · have he : (xs.map code).toFinset = ((step v xs).map code).toFinset := by
      rw [map_set,map_set,h]
    rw [if_pos he,dif_pos h]
  · have he : (xs.map code).toFinset ≠ ((step v xs).map code).toFinset := by
      intro he
      rw [map_set,map_set] at he
      exact h (Finset.image_injective code_injective he)
    rw [if_neg he,dif_neg h]
    exact search_correct v (step v xs)
termination_by Fintype.card (seed s) - xs.toFinset.card
decreasing_by apply strict; assumption

/-- Starting from the identity, use only the truncated coefficients of
the fixed generator list. Displacement proves surjectivity of this list
search for every truncation. -/
theorem search_seed {I : Type} {r : ℕ} (u : I → Γ) (order : Fin r ≃ I)
    (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ) (t : ℕ) :
    let m := t+2
    let v := (List.finRange r).map (fun i => pack m (coefficients (u (order i)).val.val))
    ∃ xs, search m v [pack m (coefficients 1)] = some xs ∧ xs.Nodup ∧
      (∀ x, x ∈ xs ↔ ∃ g : seed m, code g = x) ∧ xs.length = Fintype.card (seed m) := by
  classical
  intro m v
  let a := (List.finRange r).map fun i => project m (u (order i))
  let z := (enumerate a [1]).value
  have hv : a.map code = v := by simp [a,v,Function.comp_def,code_project]
  have he := search_correct a [1]
  rw [hv,List.map_singleton,code_one] at he
  obtain ⟨hn,hall,_⟩ := seedOrder u order inv hi hk hd t
  have hmem (x : seed m) : x ∈ z := hall x
  have hnod : z.Nodup := hn
  refine ⟨z.map code,he,hnod.map code_injective,?_,?_⟩
  · intro x
    simp only [List.mem_map,hmem,true_and]
  · have hz : z.toFinset = Finset.univ := by ext; simp [hmem]
    rw [List.length_map,← List.toFinset_card_of_nodup hnod,hz,Finset.card_univ]

end
end QLDPCEncoding.FreeSeed.Arithmetic
