import QLDPCEncoding.NumberedRows

namespace QLDPCEncoding.AddressLevel

variable {A : Type} {a r b f : ℕ}
    (labels : Fin a ≃ A) (flip : A → A) (H J : Matrix (Fin r) A Bit)

/-- Emit two self-delimiting bit streams. The work fields count writing only. -/
def Recipe.streams (R : Recipe A) (U : Fin b → Bits A) (V : Fin f → Bits A) (t : ℕ) :=
  (R.run t).map fun Z =>
    (writeRows (xRecords Z labels flip H V), writeRows (zRecords Z labels flip J U))

variable [Fintype A] {Y : ℕ → Type} [∀ t, Group (Y t)] [∀ t, Fintype (Y t)]
    (U : Module.Basis (Fin b) Bit H.mulVecLin.ker)
    (V : Module.Basis (Fin f) Bit J.mulVecLin.ker)
    (L : ∀ t, PairedLabels A (Y t)) {height : ℕ}

def Streamed (h : ℕ) : Prop :=
  ∃ (R : Recipe A) (as : Fin (Fintype.card A) ≃ A) (rev : A → A), R.height = h ∧ R.Sound ∧
    ∀ t : ℕ, let _ : DecidableEq (Y t) := Classical.decEq _
             ∃ Z, R.run t = some Z ∧ Z.Represents (L t).generator ∧
               CheckListing Z as rev H J (L t) U V ∧ R.Bounded t Z ∧
               let u := fun i => (U i).val
               let v := fun i => (V i).val
               let x := xRecords Z as rev H v
               let z := zRecords Z as rev J u
               R.streams as rev H J u v t = some (writeRows x,writeRows z) ∧
               RowBudget x (Fintype.card A) (OrderedNativeChecks.products (fun h => (h,h))
                 (OrderedNativeChecks.emitX Z.ops.mul Z.label Z.label rev rev as as
                   (Equiv.refl _) (Equiv.refl _) Z.order H v)) ∧
               RowBudget z (Fintype.card A) (OrderedNativeChecks.products (fun h => (!h,h))
                 (OrderedNativeChecks.emitZ Z.ops.mul Z.label Z.label rev rev as as
                   (Equiv.refl _) (Equiv.refl _) Z.order u J))

theorem Listed.streamed (hl : Listed H J U V L height) :
    Streamed H J U V L height := by
  obtain ⟨R,as,rev,hr,hs,h⟩ := hl
  refine ⟨R,as,rev,hr,hs,fun t => ?_⟩
  let _ : DecidableEq (Y t) := Classical.decEq _
  obtain ⟨Z,hz,hg,hc,hcost⟩ := h t
  refine ⟨Z,hz,hg,hc,hcost,?_,xBudget _ _ _ _ _,zBudget _ _ _ _ _⟩
  simp only [Recipe.streams,hz,Option.map_some]

end QLDPCEncoding.AddressLevel
