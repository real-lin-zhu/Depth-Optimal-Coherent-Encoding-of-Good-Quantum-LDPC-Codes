import QLDPCEncoding.KernelEndpoints

namespace QLDPCEncoding.FastLine
open TailProjection AdditiveFFT

variable {I X K : Type}

def Included (a : TailImage I) (b : TailImage X) : Prop :=
  a.2.flatten.length ≤ b.2.flatten.length ∧ a.2.length ≤ b.2.length

theorem Included.trans {a : TailImage I} {b : TailImage X} {c : TailImage K}
    (hab : Included a b) (hbc : Included b c) : Included a c :=
  ⟨hab.1.trans hbc.1,hab.2.trans hbc.2⟩

theorem Included.sum_left (a b : TailImage I) : Included a (sumRows a b) := by
  unfold Included
  rw [(plus_size a b).1,(plus_size a b).2]
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem Included.sum_right (a b : TailImage I) : Included b (sumRows a b) := by
  unfold Included
  rw [(plus_size a b).1,(plus_size a b).2]
  exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩

variable [Fintype I] [DecidableEq I] (o : VisitOrder I) (a l h b : TailImage I)

theorem included_step (k : ℕ) : Included b (recursiveRows o a l h b k) := by
  let u := dyadicRows o (thenRows o b a) k
  let w := sumRows (unitRows o) (thenRows o l a)
  have hx : Included b (thenRows o u b) := then_size o u b
  have hy : Included (thenRows o u b) (thenRows o w (thenRows o u b)) := then_size o _ _
  exact ((hx.trans hy).trans (Included.sum_right l _)).trans (Included.sum_left _ _)

variable [Fintype K] [DecidableEq K] [Nonempty K] (ko : VisitOrder K)

omit [Fintype I] [DecidableEq I] in
theorem included_columns : Included b (columns ko b) := by
  have hp : 0 < ko.items.length := List.length_pos_of_mem (ko.all (Classical.arbitrary _))
  unfold Included columns repeatRows
  dsimp only
  erw [CNOT.embedLayers_gateCount,CNOT.embedLayers_gateCount,CNOT.parallelOn_gateCount,
    CNOT.embedLayers_depth,CNOT.embedLayers_depth,CNOT.parallelOn_depth]
  exact ⟨Nat.le_mul_of_pos_left _ hp,le_rfl⟩

theorem included_physical {Y : Type} (layout : I × K ≃ X × Y) (v : VisitOrder (I × K))
    (u : TailImage (X × Y)) (r s : TailImage (I × K)) (k : ℕ) :
    Included b (physicalStep layout v ko u r s b k) := by
  have ht := (included_columns b ko).trans
    (included_step v (relabelRows layout.symm u) r s (columns ko b) k)
  simp only [Included,physicalStep,relabelRows,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth] at ht ⊢
  exact ht

theorem passBudget_all {m v g l g' l' : ℕ} (hm : m ≤ v) (hg : g ≤ g') (hl : l ≤ l') :
    passBudget m g l ≤ passBudget v g' l' := by
  unfold passBudget passWidth
  gcongr <;> decide

end QLDPCEncoding.FastLine

namespace QLDPCEncoding.FastLine
open AdditiveFFT TailProjection
variable {I G A K : Type} [Fintype A] [DecidableEq A] [Group G] [CommGroup K]
    [Fintype K] [DecidableEq K] {m : ℕ}

theorem kernel_included (k : ℕ) (hz : 2^(k+1) < m)
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) {result : KernelPair I G A}
    (hr : kernelLayers k hz layout jo e go ts x = some result) (b : TailImage A) :
    Included b (result.2 b) := by
  unfold kernelLayers at hr
  dsimp only at hr
  obtain ⟨l,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨h,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  let v := (WireOrder.masks (Equiv.refl (Fin m))).toVisitOrder
  let ko : VisitOrder K := ⟨v.items.map e,v.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,v.all _,e.apply_symm_apply y⟩⟩
  let o := ((WireOrder.numbered jo).pairs (WireOrder.labels ko)).toVisitOrder
  exact included_physical b ko layout o (sparseRows go ts) l h k

end QLDPCEncoding.FastLine
