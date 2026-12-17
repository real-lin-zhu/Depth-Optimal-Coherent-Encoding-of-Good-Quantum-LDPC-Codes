import QLDPCEncoding.NumericPasses

namespace QLDPCEncoding.FastLine.NumericRows
open TailProjection AdditiveFFT

variable {I G A K : Type} [Group G] [DecidableEq I] [DecidableEq G]
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    {m : ℕ} (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (out : Fin (Fintype.card A*2^m) ≃ I × G)

def emitFrom (a : NumericRows) (l h : NumericRows) (k : ℕ) :
    (ℕ → Counted NumericRows) × (NumericRows → Counted NumericRows) :=
  let o := kernelEnum jo (Equiv.refl _) e
  let n := Fintype.card A*2^m
  (fun j => do
    let x ← emitSeed n a l h j k
    emit (reindex o out layout x),
   fun b => do
    let x ← emitRecurse n a l h (lift (Fintype.card A) (2^m) b) k
    emit (reindex o out layout x))

def emitAssembly (l h : NumericRows) (k : ℕ) :=
  let o := kernelEnum jo (Equiv.refl _) e
  emitFrom layout jo e out (translations (o.trans layout) go ts) l h k

theorem volume_reindex {X Y : Type} {n : ℕ} (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y)
    (x : NumericRows) : (reindex o p e x).volume = x.volume := by
  simp only [volume,reindex,cells_rename]

omit [Fintype K] in
theorem emitAssembly_spec (l h : NumericRows) (k : ℕ) :
    let t := emitAssembly layout jo e go ts out l h k
    let a := assemble layout jo e go ts out l h k
    (∀ j, (t.1 j).value = a.1 j ∧ (t.1 j).work ≤ 19*(a.1 j).volume) ∧
    (∀ b, (t.2 b).value = a.2 b ∧ (t.2 b).work ≤ 19*(a.2 b).volume) := by
  let o := kernelEnum jo (Equiv.refl _) e
  let n := Fintype.card A*2^m
  let a := translations (o.trans layout) go ts
  constructor
  · intro j
    obtain ⟨he,hw⟩ := emitSeed_spec n a l h j k
    rw [he] at hw
    unfold n a o at he hw
    simp only [emitAssembly,emitFrom,assemble,Counted.bind_value,Counted.bind_work,emit,he,volume_reindex]
    exact ⟨trivial,by omega⟩
  · intro b
    obtain ⟨he,hw⟩ := emitRecurse_spec n a l h (lift (Fintype.card A) (2^m) b) k
    rw [he] at hw
    unfold n a o at he hw
    simp only [emitAssembly,emitFrom,assemble,Counted.bind_value,Counted.bind_work,emit,he,volume_reindex]
    exact ⟨trivial,by omega⟩

end QLDPCEncoding.FastLine.NumericRows
