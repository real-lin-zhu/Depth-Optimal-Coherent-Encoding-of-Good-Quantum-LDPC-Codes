import QLDPCEncoding.ClassLayers

namespace QLDPCEncoding.AdditiveFFT

namespace DegreeCache
variable {n : ℕ} {α : Fin n → Type 1}

/-- The array holds the dependent results of all degree classes, including
failures. Both the completeness check and the layer merger read this array. -/
def entries (f : ∀ i, Option (α i)) : Array (Σ i, Option (α i)) :=
  Array.ofFn fun i => ⟨i,f i⟩

theorem size (f : ∀ i, Option (α i)) : (entries f).size = n := by
  simp [entries]

theorem entry (f : ∀ i, Option (α i)) (i : Fin n) :
    (entries f)[i.val]'(by rw [size]; exact i.isLt) = ⟨i,f i⟩ := by
  simp [entries]

private def read (xs : Array (Σ i, Option (α i))) (i : Fin n) (h : i.val < xs.size)
    (he : xs[i.val].1 = i) : Option (α i) := he ▸ xs[i.val].2

def cache (f : ∀ i, Option (α i)) : ∀ i, Option (α i) :=
  let xs := entries f
  fun i => read xs i (by unfold xs; rw [size]; exact i.isLt) (congrArg Sigma.fst (entry f i))

theorem cache_eq (f : ∀ i, Option (α i)) : cache f = f := by
  funext i
  have aux (x : Σ j, Option (α j)) (h : x = ⟨i,f i⟩) :
      ∀ he : x.1 = i, (he ▸ x.2 : Option (α i)) = f i := by
    subst x
    intro he
    rfl
  exact aux _ (entry f i) (congrArg Sigma.fst (entry f i))

end DegreeCache
end QLDPCEncoding.AdditiveFFT
