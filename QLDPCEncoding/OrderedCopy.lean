import QLDPCEncoding.NodeReturn
import QLDPCEncoding.OrderedFamily

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
variable {Y : Type}

def copyPlacement (Y : Type) : GatePlacement Y Y (Y ⊕ Y) :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,⟨Sum.inr,Sum.inr_injective⟩,fun _ _ => Sum.inl_ne_inr⟩

def copyRows (o : VisitOrder Y) :=
  CNOT.embedLayers ((Equiv.refl Y).sumCongr (Equiv.sumEmpty Y Empty).symm).toEmbedding
    [localCopy (copyPlacement Y) o.items]

theorem copyLeaf [Fintype Y] [DecidableEq Y] (o : VisitOrder Y) :
    ∃ A : CleanAddition (LinearMap.id : Module.End Bit (Bits Y)) Empty,
      A.layers.length = 1 ∧ A.layers.flatten.length = Fintype.card Y ∧
      A.layers = copyRows o := by
  let p := copyPlacement Y
  let L := [localCopy p o.items]
  obtain ⟨valid,len,run⟩ := localCopy_spec p o.items ⟨o.unique,o.all⟩
  have hv : CNOT.ValidLayers L := by
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact valid
  have hr (x y : Bits Y) :
      CNOT.run L.flatten (Sum.elim x y) = Sum.elim x (y + LinearMap.id (R := Bit) x) := by
    rw [show L.flatten = localCopy p o.items by simp [L],run]
    funext t
    cases t with
    | inl i => exact p.run_emit_off_target _ _ _ (fun _ => Sum.inr_ne_inl)
    | inr j =>
      have h := p.run_emit_target (BorrowedReadout.copy Y) (Sum.elim x y) j
      rw [BorrowedReadout.copy,Matching.linear_ofEquiv] at h
      exact h
  refine ⟨CleanAddition.ofTwoRegisters L hv hr,?_,?_,rfl⟩
  · exact (CleanAddition.ofTwoRegisters_resources L hv hr).2
  · rw [(CleanAddition.ofTwoRegisters_resources L hv hr).1]
    simpa only [L,List.flatten_singleton] using len

variable {U R : Type} [Fintype U] [Fintype R]

def coefficientOrder (ord : RowOrders U R) (r : ℕ) : VisitOrder (Σ _ : Active U r, R) :=
  let h := Suffix.activeMasks_spec ord.vars r
  let o : VisitOrder (Active U r) := ⟨_,h.1,h.2.1⟩
  o.join fun _ => ⟨_,(sites_spec ord.rows).1,(sites_spec ord.rows).2⟩

def valueOrder (ord : RowOrders U R) : VisitOrder (R × Finset U) :=
  let h := subsets_spec ord.vars
  let o : VisitOrder R := ⟨_,(sites_spec ord.rows).1,(sites_spec ord.rows).2⟩
  let v := o.join (V := fun _ => Finset U) fun _ => ⟨_,h.1,h.2.1⟩
  let e : (Σ _ : R, Finset U) ≃ R × Finset U := Equiv.sigmaEquivProd R (Finset U)
  ⟨v.items.map e,v.unique.map e.injective,fun x =>
    List.mem_map.mpr ⟨e.symm x,v.all _,e.apply_symm_apply _⟩⟩

end
end QLDPCEncoding.AdditiveFFT
