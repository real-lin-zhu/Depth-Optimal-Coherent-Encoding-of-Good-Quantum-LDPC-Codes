import QLDPCEncoding.GroupFactor

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset
variable {U R T : Type} (a : R → U) (r : ℕ)

def eval (U : Type) (r : ℕ) : Bits (Active U r) →ₗ[Bit] Bits (Finset U) :=
  LinearMap.pi fun t => ∑ S ∈ t.powerset,
    if h : S.card ≤ r then LinearMap.proj ⟨S,h⟩ else 0

abbrev ExceptVar (u : U) := {v : U // v ≠ u}

abbrev childVars (a : R → U) : T ⊕ R → Type
  | .inl _ => U
  | .inr i => ExceptVar (a i)

def forget (u : U) : ExceptVar u ↪ U := Function.Embedding.subtype _

theorem missing (u : U) (t : Finset (ExceptVar u)) : u ∉ t.map (forget u) :=
  fun h => (property_of_mem_map_subtype (p := fun v => v ≠ u) t h) rfl

variable [DecidableEq U]

def omitSet (u : U) (t : Finset U) := t.subtype fun v => v ≠ u

theorem forgetOmit (u : U) (t : Finset U) (h : u ∉ t) : (omitSet u t).map (forget u) = t :=
  subtype_map_of_mem (by intro v hv he; exact h (he ▸ hv))

theorem omitForget (u : U) (t : Finset (ExceptVar u)) :
    omitSet u (t.map (forget u)) = t :=
  map_injective (forget u) (forgetOmit _ _ (missing u t))

theorem omitCard (u : U) (t : Finset U) (h : u ∉ t) : (omitSet u t).card = t.card := by
  rw [← card_map (f := forget u),forgetOmit _ _ h]

def subInputs : (Σ k : T ⊕ R, Active (childVars a k) r) ≃ ChildCoeffs a T r where
  toFun
    | ⟨.inl j,s⟩ => .inl (s,j)
    | ⟨.inr i,s⟩ => .inr ⟨⟨(i,s.val.map (forget (a i))),missing _ _⟩,by
        simp only [card_map]; exact s.property⟩
  invFun
    | .inl (s,j) => ⟨.inl j,s⟩
    | .inr ⟨⟨(i,s),h⟩,hs⟩ => ⟨.inr i,⟨omitSet (a i) s,by
        exact (omitCard (a i) s h).le.trans hs⟩⟩
  left_inv := by
    rintro ⟨j|i,s⟩
    · rfl
    · apply congrArg (Sigma.mk (Sum.inr i : T ⊕ R))
      exact Subtype.ext (omitForget _ _)
  right_inv := by
    rintro (⟨s,j⟩|⟨⟨⟨i,s⟩,h⟩,hs⟩)
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Prod.ext rfl (forgetOmit _ _ h))))

def subOutputs : (Σ k : T ⊕ R, Finset (childVars a k)) ≃ ChildTables a T where
  toFun
    | ⟨.inl j,s⟩ => .inl (s,j)
    | ⟨.inr i,s⟩ => .inr ⟨(i,s.map (forget (a i))),missing _ _⟩
  invFun
    | .inl (s,j) => ⟨.inl j,s⟩
    | .inr ⟨(i,s),_⟩ => ⟨.inr i,omitSet (a i) s⟩
  left_inv := by
    rintro ⟨j|i,s⟩
    · rfl
    · exact congrArg (Sigma.mk (Sum.inr i : T ⊕ R)) (omitForget (a i) s)
  right_inv := by
    rintro (⟨s,j⟩|⟨⟨i,s⟩,h⟩)
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (forgetOmit _ _ h)))

omit [DecidableEq U] in
theorem mappedSubsets {X : Type} (e : X ↪ U) (s : Finset X) :
    (s.map e).powerset = s.powerset.map (mapEmbedding e).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hb))
  · simp

/-- A child bank is the direct sum of ordinary degree-capped evaluations.
The shared rows retain every suffix variable. Each residual row loses
exactly the variable selected by its assignment. -/
theorem recursiveChildren (x : Bits (ChildCoeffs a T r)) :
    childEval a r x ∘ subOutputs a =
      CleanAddition.blockMap (fun k : T ⊕ R => eval (childVars a k) r)
        (x ∘ subInputs a r) := by
  funext p
  rcases p with ⟨j|i,s⟩
  · change childEval a r x (.inl (s,j)) =
      eval U r (fun u => x (.inl (u,j))) s
    simp only [childEval,eval,LinearMap.pi_apply,Sum.elim_inl,LinearMap.sum_apply]
    apply sum_congr rfl
    intro b _
    by_cases h : b.card ≤ r
    · rw [dif_pos h,dif_pos h]; rfl
    · rw [dif_neg h,dif_neg h]; rfl
  · change childEval a r x (.inr ⟨(i,s.map (forget (a i))),missing _ _⟩) =
      eval (ExceptVar (a i)) r (fun u => x (subInputs a r ⟨.inr i,u⟩)) s
    simp only [childEval,eval,LinearMap.pi_apply,Sum.elim_inr,LinearMap.sum_apply,
      mappedSubsets,sum_map]
    apply sum_congr rfl
    intro b _
    have hb : (b.map (forget (a i))).card = b.card := card_map _
    by_cases h : b.card ≤ r
    · rw [dif_pos ⟨hb.le.trans h,missing _ _⟩,dif_pos h]; rfl
    · rw [dif_neg (fun hh => h (hb.ge.trans hh.1)),dif_neg h]; rfl

instance childDec (k : T ⊕ R) : DecidableEq (childVars a k) := by
  cases k <;> infer_instance

instance childFinite [Fintype U] (k : T ⊕ R) : Fintype (childVars a k) := by
  cases k <;> infer_instance

theorem childDimensions [Fintype U] (t : T) (i : R) :
    Fintype.card (childVars a (Sum.inl t : T ⊕ R)) = Fintype.card U ∧
    Fintype.card (childVars a (Sum.inr i : T ⊕ R)) + 1 = Fintype.card U := by
  refine ⟨rfl,?_⟩
  change Fintype.card (ExceptVar (a i)) + 1 = _
  rw [Fintype.card_subtype_compl (fun j => j = a i)]
  simp
  have := Fintype.card_pos_iff.mpr (show Nonempty U from ⟨a i⟩)
  omega

/-- Wire the individual child algorithms into the split. No gates
are charged for the two changes of wire names. -/
theorem childCircuit [DecidableEq T] [DecidableEq R] [Fintype T] [Fintype R]
    {V : T ⊕ R → Type} [∀ k, DecidableEq (V k)]
    (A : ∀ k : T ⊕ R, CleanAddition (eval (childVars a k) r) (V k))
    (n : ℕ) (h : ∀ k, (A k).layers.length ≤ n) :
    ∃ B : CleanAddition (childEval (T := T) a r) (Σ k, V k),
      B.layers.length = n ∧ B.layers.flatten.length = ∑ k, (A k).layers.flatten.length := by
  obtain ⟨B,d,g⟩ := CleanAddition.parallelTables A n h
  let i := subInputs (T := T) a r
  let j := subOutputs (T := T) a
  have he : (LinearEquiv.funCongrLeft Bit Bit j.symm).toLinearMap.comp
      ((CleanAddition.blockMap (fun k : T ⊕ R => eval (childVars a k) r)).comp
        (LinearEquiv.funCongrLeft Bit Bit i).toLinearMap) = childEval a r := by
    apply LinearMap.ext
    intro x
    funext p
    obtain ⟨t,rfl⟩ := j.surjective p
    change CleanAddition.blockMap (fun k : T ⊕ R => eval (childVars a k) r) (x ∘ i) (j.symm (j t)) = _
    rw [j.symm_apply_apply]
    exact (congrFun (recursiveChildren a r x) t).symm
  rw [← he]
  obtain ⟨g',d'⟩ := B.reindex_resources i j
  exact ⟨B.reindex i j,d'.trans d,g'.trans g⟩

end
end QLDPCEncoding.AdditiveFFT
