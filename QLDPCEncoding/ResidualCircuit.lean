import QLDPCEncoding.OrderedSites
import QLDPCEncoding.BorrowedReadout

/-! Two-layer restoration of omitted residual variables in Appendix E.2. -/
namespace QLDPCEncoding.AdditiveFFT
section
open Finset BorrowedReadout
variable {R U : Type} [DecidableEq U] (a : R → U)

abbrev Residual := {p : R × Finset U // a p.1 ∉ p.2}

def strip (p : R × Finset U) : Residual a :=
  ⟨(p.1,p.2.erase (a p.1)),notMem_erase _ _⟩

def restore (b : Bool) (p : Residual a) : R × Finset U :=
  (p.val.1,if b then insert (a p.val.1) p.val.2 else p.val.2)

theorem stripRestore (b : Bool) (p : Residual a) :
    strip a (restore a b p) = p := by
  obtain ⟨⟨i,t⟩,h⟩ := p
  change a i ∉ t at h
  cases b <;> simp [strip,restore,h]

theorem restoreStrip (p : R × Finset U) :
    restore a (decide (a p.1 ∈ p.2)) (strip a p) = p := by
  by_cases h : a p.1 ∈ p.2
  · simp [strip,restore,h]
  · simp [strip,restore,h]

theorem restoredBit (b : Bool) (p : Residual a) :
    decide (a (restore a b p).1 ∈ (restore a b p).2) = b := by
  cases b <;> simp [restore,p.property]

def duplicate (b : Bool) :
    GatePlacement (Residual a) (Residual a) (Residual a ⊕ (R × Finset U)) where
  control := ⟨Sum.inl,Sum.inl_injective⟩
  target := ⟨Sum.inr ∘ restore a b,Sum.inr_injective.comp
    (Function.LeftInverse.injective (stripRestore a b))⟩
  separate _ _ := Sum.inl_ne_inr

variable [Fintype U] [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem volumeResidual :
    2 * Fintype.card (Residual a) = Fintype.card R * 2 ^ Fintype.card U := by
  let e : Bool × Residual a ≃ R × Finset U :=
    ⟨fun p => restore a p.1 p.2,fun p => (decide (a p.1 ∈ p.2),strip a p),
      fun p => Prod.ext (restoredBit a p.1 p.2) (stripRestore a p.1 p.2),restoreStrip a⟩
  simpa using Fintype.card_congr e

theorem duplicateRun (b : Bool) (x : Bits (Residual a)) (y : Bits (R × Finset U)) :
    CNOT.run ((duplicate a b).emit (copy _)) (Sum.elim x y) =
      Sum.elim x (fun p => y p + if decide (a p.1 ∈ p.2) = b then x (strip a p) else 0) := by
  funext w
  cases w with
  | inl i => exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  | inr p =>
    by_cases h : decide (a p.1 ∈ p.2) = b
    · subst b
      have he := (duplicate a (decide (a p.1 ∈ p.2))).run_emit_target
        (copy _) (Sum.elim x y) (strip a p)
      rw [copy,Matching.linear_ofEquiv] at he
      simpa only [copy,duplicate,Function.Embedding.coeFn_mk,Function.comp_apply,restoreStrip,
        Sum.elim_inr,Sum.elim_inl,Equiv.refl_symm,Equiv.refl_apply,if_true] using he
    · rw [GatePlacement.run_emit_off_target _ _ _ _ (by
        intro t ht
        have he : restore a b t = p := Sum.inr.inj ht
        exact h (he ▸ restoredBit a b t))]
      simp only [Sum.elim_inr,h,if_false,add_zero]

variable {m n : ℕ} (vars : Fin n ≃ U) (rows : Fin m ≃ R)

def residualOrder : List (Residual a) :=
  (sites rows ×ˢ subsets vars).filterMap fun p =>
    if h : a p.1 ∉ p.2 then some ⟨p,h⟩ else none

omit [Fintype U] [Fintype R] [DecidableEq R] in
theorem residualOrder_spec :
    (residualOrder a vars rows).Nodup ∧ ∀ p, p ∈ residualOrder a vars rows := by
  obtain ⟨hn,ha⟩ := sites_spec rows
  obtain ⟨hn',ha',_⟩ := subsets_spec vars
  constructor
  · apply List.Nodup.filterMap _ (hn.product hn')
    intro x y b hx hy
    split at hx
    · split at hy
      · cases hx
        cases hy
        rfl
      · cases hy
    · cases hx
  · rintro ⟨p,hp⟩
    exact List.mem_filterMap.mpr ⟨p,List.mem_product.mpr ⟨ha _,ha' _⟩,by simp [hp]⟩

include vars rows in
def residualRows :=
  let D := fun b => localCopy (duplicate a b) (residualOrder a vars rows)
  CNOT.embedLayers ((Equiv.refl (Residual a)).sumCongr
    (Equiv.sumEmpty (R × Finset U) Empty).symm).toEmbedding [D false,D true]

theorem residualCircuit :
    ∃ A : CleanAddition (LinearMap.funLeft Bit Bit (strip a)) Empty,
      A.layers = residualRows a vars rows ∧
      A.layers.length = 2 ∧ A.layers.flatten.length = Fintype.card R * 2 ^ Fintype.card U := by
  let D := fun b => localCopy (duplicate a b) (residualOrder a vars rows)
  have hd (b : Bool) := localCopy_spec (duplicate a b) _ (residualOrder_spec a vars rows)
  let L := [D false,D true]
  have hv : CNOT.ValidLayers L := by
    intro l h
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (hd false).1
    · exact (hd true).1
  have hr (x : Bits (Residual a)) (y : Bits (R × Finset U)) :
      CNOT.run L.flatten (Sum.elim x y) =
        Sum.elim x (y + LinearMap.funLeft Bit Bit (strip a) x) := by
    simp only [L,List.flatten_cons,List.flatten_nil,List.append_nil,CNOT.run_append,D,
      (hd false).2.2,(hd true).2.2,duplicateRun]
    congr 1
    funext p
    by_cases h : a p.1 ∈ p.2 <;> simp [h]
  refine ⟨CleanAddition.ofTwoRegisters L hv hr,rfl,?_⟩
  obtain ⟨g,d⟩ := CleanAddition.ofTwoRegisters_resources L hv hr
  rw [g,d,← volumeResidual a]
  simp only [L,D,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,
    (hd false).2.1,(hd true).2.1,two_mul,List.length_cons,List.length_nil,and_self]

end
end QLDPCEncoding.AdditiveFFT
