import QLDPCEncoding.ClassStream
import QLDPCEncoding.PeelStream
import QLDPCEncoding.WeaveTree

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open FastLine.NumericRows CleanAddition

set_option maxHeartbeats 900000
variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]

def merge (w : ℕ) (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (k L : ℕ) {J : Type} {m : ℕ} (key : J ≃ Σ i, ClassKey m P U k i)
    (C : ∀ i : Degree P k, ClassLayers U (DegreeRow P k i) m (k-i.val)) :
    Counted (PairedLayers J (Active (P ⊕ U) k) (Finset (P ⊕ U))) :=
  let layout := tableLayout (X := RowInput P U k)
    (Y := fun i => (C i).inputs) (V := fun i => (C i).temp)
  let e := (inputOrder (P := P) (U := U) k).symm.sumCongr
    ((Equiv.refl (Σ i, (C i).inputs)).sumCongr (Equiv.refl (Σ i, (C i).temp)))
  let pre := classes (fun i => (C i).prepare) (12*(10*L+1)+12) w
  let first := CNOT.embedLayers e.toEmbedding (CNOT.embedLayers layout.toEmbedding pre.value)
  let raw := classes (fun i => (C i).restore) (2*(L*(L+1))+5) w
  let back := tableLayout (X := fun i => (C i).outputs)
    (Y := RowOutput P U k) (V := fun i => (C i).scratch)
  let pad := padPlacement (I := Σ i, (C i).outputs) (W := Σ i, (C i).scratch)
    (rowAddress (P := P) (U := U) k)
  let mid := CNOT.embedLayers pad (CNOT.embedLayers back.toEmbedding raw.value)
  let f := outputOnly (I := Σ i, (C i).outputs) (W := Σ i, (C i).scratch)
    (J := Finset U × Finset P)
  let pref := peeled po vo w
  let z := pref.value
  let g := (Equiv.refl (Σ i, (C i).outputs)).sumCongr
    ((tableOrder (P := P) (U := U)).sumCongr (Equiv.refl (Σ i, (C i).scratch)))
  let last := CNOT.embedLayers g.toEmbedding (CNOT.embedLayers f (CNOT.reverseLayers z) ++
    mid ++ CNOT.embedLayers f z)
  let o := (WireOrder.numbered (Equiv.refl (Degree P k)))
  ⟨⟨_,_,_,_,WireOrder.family o (fun i => (C i).temps),
    WireOrder.family o (fun i => (C i).extras),assemblePorts key (fun i => (C i).ports),first,last⟩,
    pre.work+raw.work+pref.work+
      (2*Fintype.card (Degree P k)+10*(cost first+cost last))*recordPrice w⟩

theorem merge_spec (w : ℕ) (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (k L : ℕ) {J : Type} {m : ℕ} (key : J ≃ Σ i, ClassKey m P U k i)
    (C : ∀ i : Degree P k, ClassLayers U (DegreeRow P k i) m (k-i.val))
    (hp : Fintype.card P = 10*L) (hl : 1 ≤ L) (hw : Fintype.card P ≤ w) (hu : Fintype.card U ≤ w) :
    let z := merge w po vo k L key C
    let a := assembleClasses po vo k L key C
    z.value = a ∧ z.work ≤
      (classAccess L+20*(cost a.prepare+cost a.restore))*recordPrice w := by
  let d := 12*(10*L+1)+12
  let b := 2*(L*(L+1))+5
  let n := min (Fintype.card P) k + 1
  have hn : n ≤ 10*L+1 := by
    change min (Fintype.card P) k + 1 ≤ _
    omega
  let x := fun i => (C i).prepare
  let y := fun i => (C i).restore
  obtain ⟨hx,h₁⟩ := classes_spec x d w
  obtain ⟨hy,h₂⟩ := classes_spec y b w
  intro z a
  have he : z.value = a := by
    unfold z a merge assembleClasses
    dsimp only
    erw [hx,hy,peeled_eq]
  refine ⟨he,?_⟩
  have ha : cost a.prepare =
      1+d+(readClasses x d).value.flatten.length := by
    simp only [cost,a,assembleClasses,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount]
    have hd : (readClasses x d).value.length = d := by
      rw [(readClasses_spec _ _).1,mergeClasses,List.length_map,List.length_range]
    change 1+(readClasses x d).value.length+_ = _
    rw [hd]
  have hb : 1+b+(readClasses y b).value.flatten.length ≤ cost a.restore := by
    have hd : (readClasses y b).value.length = b := by
      rw [(readClasses_spec _ _).1,mergeClasses,List.length_map,List.length_range]
    simp only [cost,a,assembleClasses,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,
      List.flatten_append,List.length_append]
    have hmid (p q r s t u : ℕ) (h : q = b) :
        1+b+t ≤ 1+(p+q+r)+(s+t+u) := by omega
    exact hmid _ _ _ _ _ _ hd
  have hz : (peeledRows po vo).flatten.length ≤ cost a.restore := by
    simp only [cost,a,assembleClasses,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,
      List.flatten_append,List.length_append]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  change (classes x d w).work + (classes y b w).work + (peeled po vo w).work +
    (2*Fintype.card (Degree P k)+10*(cost z.value.prepare+cost z.value.restore))*recordPrice w ≤ _
  rw [he,show Fintype.card (Degree P k) = n from Fintype.card_fin _]
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h₁ h₂) (peeled_work po vo (by omega) hw hu)) _).trans
  rw [← add_mul,← add_mul,← add_mul]
  apply Nat.mul_le_mul_right
  have h₃ := Nat.mul_le_mul_left d (Nat.mul_le_mul_right (d+2) hn)
  have h₄ := Nat.mul_le_mul_left b (Nat.mul_le_mul_right (b+2) hn)
  change d+d*(n*(d+2))+3*(readClasses x d).value.flatten.length+
    (b+b*(n*(b+2))+3*(readClasses y b).value.flatten.length)+4*(peeledRows po vo).flatten.length+_ ≤
    (2*(10*L+1)+d*((10*L+1)*(d+2))+b*((10*L+1)*(b+2)))+_
  omega

end QLDPCEncoding.AdditiveFFT.LayerStream
