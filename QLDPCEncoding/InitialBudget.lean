import QLDPCEncoding.InitialEmission

namespace QLDPCEncoding.AdditiveFFT.InitialEmission
open TableProgram

theorem total {u p m a b n : ℕ} (hu : u ≤ m) (hp : p ≤ m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : n ≤ a) :
    1 + a*(u*(u+1)+4*u+5) +
      (n*(b*(20*(p+2)^2)+1+(2*p+1)+(2*p+1)*b) +
        (2*p+1)*(1+n*(2*p+1+2)+n*((2*p+1)*b))) +
      2*(2*p+1+(2*p+1)*b*n) ≤ a*b*(100*(m+2)^2) := by
  calc
    _ ≤ a*b + a*b*(m*(m+1)+4*m+5) +
      (a*(b*(20*(m+2)^2)+b+(2*m+1)*b+(2*m+1)*b) +
        (2*m+1)*(a*b+a*b*(2*m+1+2)+a*((2*m+1)*b))) +
      2*((2*m+1)*(a*b)+(2*m+1)*b*a) := by
        have h : 1 ≤ a*b := Nat.mul_le_mul ha hb
        have h₁ : n ≤ a*b := hn.trans (Nat.le_mul_of_pos_right _ hb)
        have h₂ : 2*p+1 ≤ (2*m+1)*b := (show 2*p+1 ≤ 2*m+1 by omega).trans
          (Nat.le_mul_of_pos_right _ hb)
        have h₃ : 2*p+1 ≤ (2*m+1)*(a*b) := (show 2*p+1 ≤ 2*m+1 by omega).trans
          (Nat.le_mul_of_pos_right _ h)
        have h₄ : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
        gcongr
    _ ≤ _ := by ring_nf; omega

variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)

theorem emit_work {m : ℕ} (k : ℕ) (hm : 4 ≤ m) (h : Fintype.card U + Fintype.card P = m) :
    (emit po vo k).work ≤ 2^m*m^10 := by
  let p := Fintype.card P
  let u := Fintype.card U
  let xs := Suffix.activeMasks vo k
  let f := fun b : Active U k => fiber po (k-b.val.card)
  have hn : xs.length ≤ 2^u := (Suffix.activeMasks_spec vo k).2.2
  have hx : xs.length = Fintype.card (Active U k) := by
    have he : xs.toFinset = Finset.univ := Finset.eq_univ_of_forall
      fun i => List.mem_toFinset.mpr ((Suffix.activeMasks_spec vo k).2.1 i)
    rw [← List.toFinset_card_of_nodup (Suffix.activeMasks_spec vo k).1,he,Finset.card_univ]
  have hw := materialize_work f xs (2*p+1) (2^p*(20*(p+2)^2)) ((2*p+1)*2^p)
    (fun i _ => (fiber_spec po _).2.2) (fun i _ => (fiber_spec po _).1.le)
    (fun i _ => (fiber_spec po _).2.1)
  obtain ⟨A,hd,hg,he⟩ := sliceCircuit k po vo
  change (Suffix.scanActive vo k).work +
    (materialize f (Suffix.scanActive vo k).value (2*p+1)).work +
    2*((emit po vo k).value.length+(emit po vo k).value.flatten.length) ≤ _
  rw [Suffix.scanActive_eq,emit_eq,← he,hd]
  rw [← hx] at hg
  apply (Nat.add_le_add (Nat.add_le_add (Suffix.scanActive_work vo k) hw)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hg _))).trans
  change u+p = m at h
  apply (total (by omega : u ≤ m) (by omega : p ≤ m) Nat.one_le_two_pow Nat.one_le_two_pow hn).trans
  rw [← pow_add,h]
  have h₁ : 100 ≤ m^6 := (show 100 ≤ 4^6 by decide).trans (Nat.pow_le_pow_left hm _)
  have h₂ : (m+2)^2 ≤ m^4 := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul h₁ h₂).trans_eq (pow_add m 6 4).symm)

/-- Reuse one emitted substitution on both sides of the supplied forest
layers. The assembly charge counts the layer headers and endpoints under
the two successive wire placements. -/
def join (k : ℕ) {W : Type}
    (middle : Counted (List (List (CNOT (AdditionWires (Σ _ : Finset P, Active U k)
      (Σ _ : Finset P, Finset U) W))))) :=
  let initial := emit po vo k
  let e := (Equiv.refl (Active (P ⊕ U) k)).sumCongr
    ((joinOutputs (P := P) (U := U)).sumCongr (Equiv.refl (SliceWork P U k W)))
  let layers := CNOT.embedLayers e.toEmbedding (CleanAddition.composeLayers initial.value middle.value)
  (⟨layers, initial.work + middle.work + 3 * (layers.length + layers.flatten.length)⟩ : Counted _)

theorem join_spec {m : ℕ} (hm : 4 ≤ m) (hmasks : Fintype.card U + Fintype.card P = m)
    (k : ℕ) {W : Type}
    (middle : Counted (List (List (CNOT (AdditionWires (Σ _ : Finset P, Active U k)
      (Σ _ : Finset P, Finset U) W))))) :
    let out := join po vo k middle
    out.value = joinSliceLayers k po vo middle.value ∧
      out.work ≤ middle.work + 2^m*m^10 +
        3 * (out.value.length + out.value.flatten.length) := by
  dsimp only
  constructor
  · simp only [join, joinSliceLayers, emit_eq]
  · have h := emit_work po vo k hm hmasks
    simp only [join]
    omega

end QLDPCEncoding.AdditiveFFT.InitialEmission
