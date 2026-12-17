import QLDPCEncoding.StreamBudget

namespace QLDPCEncoding.AddressLevel.Recipe
open BitListing AdditiveFFT
attribute [local instance] AddressLevel.eqX

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)
    (u : Fin b → Bits A) (v : Fin f → Bits A)

/-- One binary output with both check tables, Hadamards and CNOT layers.
The counter here measures only the final serialization pass. -/
def output (t : ℕ) : Option (Counted (List Bool)) :=
  if ht : 256 ≤ t then
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k).map fun ls =>
      serialize (faceOrder labels B.level).symm (faceRecords B.level labels D E u v ls)
  else none

def Outputs (t : ℕ) (ht : 256 ≤ t) : Prop :=
  let B := R.assemble (Equiv.refl (Fin r)) t ht ok
  let Z := B.level
  let a := Fintype.card A
  let n := a*(a*Z.n)
  let rows := 2*(r*(f*Z.n))+2*(b*(r*Z.n))
  ∃ ls y, B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k = some ls ∧
    R.output ok labels D E p q m k u v t = some y ∧
    (∀ x : Records (Face A A Z.X), (serialize (faceOrder labels Z).symm x).value = y.value ↔
      x = faceRecords Z labels D E u v ls) ∧
    let gates := (hadamards Z labels D E).length + ls.flatten.length
    y.work ≤ 128*((5 + 2*rows + 2*(1+ls.length)) + (rows*a^2 + 2*gates)*(1+Nat.clog 2 n))

theorem output_spec (t : ℕ) (ht : 256 ≤ t) :
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k).isSome →
    R.Outputs ok labels D E p q m k u v t ht := by
  intro B h
  obtain ⟨ls,hl⟩ := Option.isSome_iff_exists.mp h
  refine ⟨ls,serialize (faceOrder labels B.level).symm
    (faceRecords B.level labels D E u v ls),hl,?_,?_,faceRecords_work _ _ _ _ _ _ _⟩
  · unfold output
    rw [dif_pos ht]
    exact congrArg (Option.map fun l => serialize (faceOrder labels B.level).symm
      (faceRecords B.level labels D E u v l)) hl
  · intro x
    exact (faithful (faceOrder labels B.level).symm).eq_iff

theorem serialization_bound (t : ℕ) (ht : 256 ≤ t)
    (U : Module.Basis (Fin b) Bit H.mulVecLin.ker)
    (V : Module.Basis (Fin f) Bit J.mulVecLin.ker)
    (ha : 0 < Fintype.card A) :
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    letI := B.issued.finite
    letI := B.level.ops.group B.issued.legal
    ∀ (W : PairedLabels A B.level.X) (hw : W.inverse = flip) (hp : IsPGroup 2 B.level.X),
    Bundle.Scheduled (D.atGroup W hw hp) (E.atGroup W.reverseTranslations hw hp)
      U V (R.height-1) (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k) →
    let a := Fintype.card A
    let n := a*(a*B.level.n)
    ∃ y, R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
      y.work ≤ streamConstant r b f a (R.height-1)*n*(1+Nat.log 2 n)^2 := by
  intro B
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro W hw hp hs a n
  obtain ⟨ls,x,z,hls,hx,hz,_,_,_,_,hg,hd⟩ := hs
  have hlen := (hadamards_spec B.level labels D E W hw hp).2.2
  rw [← hlen] at hg
  have he : Fintype.card B.level.X = B.level.n :=
    (Fintype.card_congr B.level.order.symm).trans (Fintype.card_fin _)
  have hn : 0 < B.level.n := he ▸ Fintype.card_pos (α := B.level.X)
  rw [Fintype.card_fin,he] at hx hz hg
  rw [Fintype.card_fin] at hd
  obtain ⟨bg,bd⟩ := pivotTotals _ _ _ _ _ _ x z hx hz hg hd
  have out := R.output_spec ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val)
    t ht (Option.isSome_iff_exists.mpr ⟨ls,hls⟩)
  obtain ⟨l,y,hl,hy,_,hyw⟩ := out
  have ee : l = ls := Option.some.inj (hl.symm.trans hls)
  subst l
  exact ⟨y,hy,hyw.trans (streamArithmetic r b f a _ _ _ _ ha hn bg bd)⟩

end QLDPCEncoding.AddressLevel.Recipe
