import QLDPCEncoding.EndpointCompile
import QLDPCEncoding.RecipeMeter

namespace QLDPCEncoding.AddressLevel
open AddressOps.Edge FastLine AdditiveFFT
attribute [local instance] eqX

variable {I A C : Type} [Fintype I] [DecidableEq I] [Nonempty I] {r a c t level : ℕ}
    (rows : Fin r ≃ I)

def Instructions.extendEndpoints {B : AddressLevel A}
    (v : Instructions I B t level) (u : Fin a ≃ A) (w : Fin c ≃ C)
    (P : Matrix C A Bit) (ha : 2*c+1 ≤ a)
    {j m price : ℕ} (M : Meter ((B.extend u w P).paired j m))
    (src : EndpointCall rows B.order level v.call t price) (hle : price ≤ M.bound) :
    EndpointCall rows (B.extend u w P).order (level+1) (v.extend u w P ha rows).call t M.bound := by
  let _ := v.finite
  let _ : Nonempty B.X := ⟨B.ops.unit⟩
  let T := basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P
  let L := Nat.clog 2 (T.size+2)
  have hm : 2^256 ≤ T.size := v.wide.trans (basis_lower B u w P ha)
  have hs := gapIndex_spec T.size L hm rfl
  have hz : 2^(gapIndex L+1) < T.size :=
    (Nat.le_mul_of_pos_left _ (by have := hs.1; positivity : 0 < 16*L^2)).trans_lt hs.2.2.2
  exact checkedCompile B.ops (B.edgeIndices u) T v.legal (v.extendLaw u w P)
    rows B.order (gapIndex L) hz src (InverseListing.arithmetic M (v.extendLaw u w P))
    M.bound rfl hle (Nat.zero_lt_of_lt (rows.symm (Classical.arbitrary I)).isLt)
    v.floor (basis_lower B u w P ha)

def Recipe.endpointCall (t : ℕ) (ht : 256 ≤ t) {A : Type} :
    (R : Recipe A) → (ok : R.Sound) →
    let B := R.assemble rows t ht ok
    EndpointCall rows B.level.order R.height B.issued.call t (issuedMeter B.numbered).bound
  | .base order g one, ok => by
    rw [assemble]
    exact ⟨fun _ => none,by intro _ _ _ h; cases h⟩
  | .next prior k j m u w P, ok => by
    rw [assemble]
    rw [Sound] at ok
    let prev := prior.assemble rows t ht ok.1
    let src := endpointCall t ht prior ok.1
    let z := (prior.next k j m u w P).assemble rows t ht ⟨ok.1,ok.2⟩
    exact Instructions.extendEndpoints rows (prev.issued.pair k 95) u w P ok.2
      (j := j) (m := m) (issuedMeter z.numbered) src
      (issuedMeter_step k j m u w P prev.numbered z.numbered)

theorem Recipe.endpointCall_spec (t : ℕ) (ht : 256 ≤ t) (R : Recipe A) (ok : R.Sound)
    (hh : 0 < R.height) (hrt : r ≤ t) :
    let B := R.assemble rows t ht ok
    ∀ ts y, B.layers ts = some y →
      ∃ z, (R.endpointCall rows t ht ok).run ts = some z ∧
      z.value = NumericRows.ofRows (callOrder rows B.level.order) y ∧
      z.work ≤ ((issuedMeter B.numbered).bound+1)*callBudget R.height B.level.n y.2.flatten.length y.2.length +
        R.height*stepCharge B.level.n ts.length (issuedMeter B.numbered).bound := by
  intro B ts y he
  apply (R.endpointCall rows t ht ok).correct hrt ts y
  obtain ⟨run,h⟩ := B.active hh
  unfold Recipe.Bundle.layers at he
  change B.issued.call.layers ts = some y
  rw [h] at he ⊢
  exact he

end QLDPCEncoding.AddressLevel
