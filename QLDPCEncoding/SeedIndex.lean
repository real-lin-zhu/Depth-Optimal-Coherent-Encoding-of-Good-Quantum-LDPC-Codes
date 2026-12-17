import QLDPCEncoding.SeedFromLevel

namespace QLDPCEncoding.FreeSeed.Arithmetic

def indexProduct (rows : List (List ℕ)) (i j : ℕ) :=
  (((rows[i]?).getD [])[j]?).getD 0

/-- The decoded ordering is a proof witness. Actual products use only
the two offsets and the table of natural numbers. -/
theorem index_spec {s : ℕ} {xs : List Record} {rows : List (List ℕ)}
    (hn : xs.Nodup) (ha : ∀ x, x ∈ xs ↔ ∃ g : seed s, code g = x)
    (ht : TableSpec s xs rows) :
    ∃ order : Fin xs.length ≃ seed s,
      (∀ i, code (order i) = xs.get i) ∧
      ∀ i j : Fin xs.length, indexProduct rows i.val j.val = (order.symm (order i * order j)).val := by
  have hex (i : Fin xs.length) : ∃ g : seed s, code g = xs.get i :=
    (ha _).mp (List.get_mem _ _)
  choose f hf using hex
  have hi : Function.Injective f := by
    intro i j h
    apply hn.get_inj_iff.mp
    rw [← hf,← hf,h]
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨i,he⟩ := List.mem_iff_get.mp ((ha _).mpr ⟨g,rfl⟩)
    exact ⟨i,code_injective ((hf i).trans he)⟩
  let order := Equiv.ofBijective f ⟨hi,hs⟩
  have hv (i : Fin xs.length) : code (order i) = xs.get i := hf i
  have hh (i : Fin xs.length) : xs[i.val]? = some (code (order i)) := by
    rw [hv,List.getElem?_eq_getElem i.isLt]
    rfl
  refine ⟨order,hv,?_⟩
  intro i j
  obtain ⟨row,k,hrow,hk,hprod⟩ := ht.2.2 i.val j.val _ _ (hh i) (hh j)
  unfold indexProduct
  simp only [hrow,hk,Option.getD_some]
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp hprod
  have hidx : order ⟨k,hl⟩ = order i * order j := code_injective ((hv _).trans he)
  rw [← hidx,Equiv.symm_apply_apply]

/-- Deduplication retains last occurrences. Recover the identity and
generator indices from their records, without assuming a fixed offset. -/
theorem index_locate {s : ℕ} {xs : List Record} (hn : xs.Nodup)
    (order : Fin xs.length ≃ seed s) (hv : ∀ i, code (order i) = xs.get i)
    (g : seed s) : (locate (code g) xs).value = (order.symm g).val := by
  have he : code g = xs.get (order.symm g) := by simpa using hv (order.symm g)
  have hm : code g ∈ xs := he.symm ▸ List.get_mem _ _
  obtain ⟨hl,hv'⟩ := List.getElem?_eq_some_iff.mp (locate_value _ _ hm)
  have h : (⟨(locate (code g) xs).value,hl⟩ : Fin xs.length) = order.symm g :=
    hn.get_inj_iff.mp (hv'.trans he)
  exact congrArg Fin.val h

def indexInverse (rows : List (List ℕ)) (e : ℕ) {n : ℕ} (i : Fin n) : Option (Fin n) :=
  Fin.find? (fun j : Fin n => decide (indexProduct rows i.val j.val = e))

theorem inverse_spec {s : ℕ} {xs : List Record} {rows : List (List ℕ)}
    (hn : xs.Nodup) (order : Fin xs.length ≃ seed s)
    (hv : ∀ i, code (order i) = xs.get i)
    (hm : ∀ i j : Fin xs.length, indexProduct rows i.val j.val =
      (order.symm (order i * order j)).val) (i : Fin xs.length) :
    indexInverse rows (locate (pack s (coefficients 1)) xs).value i =
      some (order.symm (order i)⁻¹) := by
  rw [← code_one,index_locate hn order hv,indexInverse]
  let test := fun j : Fin xs.length =>
    decide (indexProduct rows i.val j.val = (order.symm 1).val)
  have ht (j : Fin xs.length) : test j = true ↔ j = order.symm (order i)⁻¹ := by
    unfold test
    rw [decide_eq_true_eq,hm,← Fin.ext_iff,order.symm.injective.eq_iff,
      mul_eq_one_iff_inv_eq,eq_comm,order.apply_eq_iff_eq_symm_apply]
  let j := order.symm (order i)⁻¹
  have hex : ∃ k, test k = true := ⟨j,(ht _).mpr rfl⟩
  change Fin.find? test = some j
  cases he : Fin.find? test with
  | none => rw [Fin.find?_eq_some_find_of_exists hex] at he; contradiction
  | some k =>
    have h : k ∈ Fin.find? test := by simp [he]
    exact congrArg some ((ht k).mp (Fin.mem_find?_iff.mp h).1)

end QLDPCEncoding.FreeSeed.Arithmetic
