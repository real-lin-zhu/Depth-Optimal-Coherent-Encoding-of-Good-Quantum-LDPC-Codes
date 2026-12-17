import QLDPCEncoding.NumericReindex

namespace QLDPCEncoding.FastLine.NumericRows
open TailProjection AdditiveFFT

variable {I G A K : Type} [Group G] [DecidableEq I] [DecidableEq G]
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    {m : ℕ} (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (out : Fin (Fintype.card A*2^m) ≃ I × G)

def assemble (l h : NumericRows) (k : ℕ) :
    (ℕ → NumericRows) × (NumericRows → NumericRows) :=
  let o := kernelEnum jo (Equiv.refl _) e
  let n := Fintype.card A*2^m
  let a := translations (o.trans layout) go ts
  (fun j => reindex o out layout (seed n a l h j k),
    fun b => reindex o out layout (recurse n a l h (lift (Fintype.card A) (2^m) b) k))

omit [Fintype K] in
theorem sparse_spec :
    let o := kernelEnum jo (Equiv.refl _) e
    ofRows (numericOrder o) (relabelRows layout.symm (sparseRows go ts)) =
      translations (o.trans layout) go ts := by
  intro o
  rw [reindex_spec (o.trans layout),translations_spec]
  let f := (o.trans layout).symm
  let n := Fintype.card A*2^m
  have h₁ (i : I × G) : convert (o.trans layout) o layout.symm (f i).val = (f i).val := by
    rw [convert,dif_pos (f i).isLt]
    change (o.symm (layout.symm ((o.trans layout) ((o.trans layout).symm i)))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have h₂ (i : I × G) : convert (o.trans layout) o layout.symm (n+(f i).val) = n+(f i).val := by
    have ht : (f i).val < n := (f i).isLt
    unfold convert
    unfold n at *
    rw [dif_neg (by omega),dif_pos (by omega)]
    simp [f]
  unfold reindex translations
  congr 1
  simp only [rename,List.map_map,Function.comp_def,Prod.map]
  apply List.map_congr_left
  intro t _
  apply List.map_congr_left
  intro g _
  exact Prod.ext (h₁ _) (h₂ _)

theorem assemble_spec (l h : TailImage (A × K)) (k : ℕ) :
    let ko := kernelOrder (Equiv.refl _) e
    let o := kernelLabels jo (Equiv.refl _) e
    let a := sparseRows go ts
    let t := assemble layout jo e go ts out (ofRows o l) (ofRows o h) k
    (∀ j, ofRows (numericOrder out) (physicalSeed layout o a l h j k) = t.1 j) ∧
    (∀ b, ofRows (numericOrder out) (physicalStep layout o ko a l h b k) =
      t.2 (ofRows (numericOrder jo) b)) := by
  let ko := kernelOrder (Equiv.refl _) e
  let o := kernelLabels jo (Equiv.refl _) e
  let u := kernelEnum jo (Equiv.refl _) e
  have he : o = numericOrder u := kernelLabels_eq jo _ _
  have hn : o.items.length = Fintype.card A*2^m := (kernel_ordinals jo _ _).length
  have hj : (numericOrder jo).items.length = Fintype.card A := (Ordinals.numbered jo).length
  have hk : ko.items.length = 2^m := by
    unfold ko
    rw [kernelOrder_eq]
    exact (Ordinals.numbered _).length
  have hr : ofRows o (relabelRows layout.symm (sparseRows go ts)) =
      translations (u.trans layout) go ts := by
    rw [he]
    exact sparse_spec layout jo e go ts
  have hc (b : TailImage A) : ofRows o (columns ko b) =
      lift (Fintype.card A) (2^m) (ofRows (numericOrder jo) b) := by
    have hl := lift_spec (numericOrder jo) b ko
    rw [hj,hk] at hl
    exact hl
  constructor
  · intro j
    unfold physicalSeed
    rw [reindex_spec u,← he,seed_spec,hr,hn]
    rfl
  · intro b
    unfold physicalStep
    rw [reindex_spec u,← he,recurse_spec,hr,hc,hn]
    rfl

end QLDPCEncoding.FastLine.NumericRows
