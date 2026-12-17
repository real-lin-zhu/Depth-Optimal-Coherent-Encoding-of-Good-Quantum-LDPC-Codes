import QLDPCEncoding.RoutedFace
import QLDPCEncoding.DigitOutput

namespace QLDPCEncoding.AddressLevel.Recipe.Bundle
open FastLine AdditiveFFT TailProjection QEC.Coding QEC.Coding.PauliSymplectic QEC.Semantics
attribute [local instance] AddressLevel.eqX
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {t : ℕ} {R : Recipe A} (B : Bundle I t R)
    (rows : Fin (Fintype.card I) ≃ I) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix I A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)

def routedEncode (w : ℕ) :=
  letI := B.issued.finite
  letI := B.level.ops.group B.issued.legal
  match B.both rows labels D E with
  | none => none
  | some (x,z) =>
    let d := (Equiv.refl I).prodCongr (Equiv.refl B.level.X)
    D.numericFace p rows labels B.level.order B.level.label (faceOrder labels B.level).symm w E q m k
      (relabelRows d x) (relabelRows d z)

theorem routedEncode_spec (w : ℕ) (ha : 0 < Fintype.card A) {ls}
    (he : B.encode rows labels D E p q m k = some ls) :
    letI := B.issued.finite
    letI := B.level.ops.group B.issued.legal
    let addr := (faceOrder labels B.level).symm
    let d := (Equiv.refl I).prodCongr (Equiv.refl B.level.X)
    ∃ x z y, B.both rows labels D E = some (x,z) ∧
      B.routedEncode rows labels D E p q m k w = some y ∧
      y.value = ls.map (List.map (SparseReadout.point addr)) ∧
      y.work ≤ D.shearCost p rows labels B.level.order B.level.label (relabelRows d x) w false +
        E.shearCost q rows labels B.level.order (fun i => (B.level.label i)⁻¹) (relabelRows d z) w true +
        (1+ls.length+ls.flatten.length)*(12*w+12) := by
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro addr d
  unfold encode at he
  unfold routedEncode
  cases h : B.both rows labels D E with
  | none => rw [h] at he; contradiction
  | some t =>
    obtain ⟨x,z⟩ := t
    rw [h] at he
    have hn : 0 < B.level.n := Nat.zero_lt_of_lt (B.level.order.symm B.level.ops.unit).isLt
    obtain ⟨y,hy,hv,hw⟩ := D.numericFace_spec p rows labels B.level.order B.level.label addr w
      E q m k (relabelRows d x) (relabelRows d z) (Nat.mul_pos ha (Nat.mul_pos ha hn)) he
    exact ⟨x,z,y,rfl,hy,hv,hw⟩

end QLDPCEncoding.AddressLevel.Recipe.Bundle
