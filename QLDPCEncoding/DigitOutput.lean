import QLDPCEncoding.DigitSchedule
import QLDPCEncoding.EncoderStream

namespace QLDPCEncoding.AddressLevel.Recipe
open BitListing AdditiveFFT
attribute [local instance] AddressLevel.eqX

def Bundle.digits {A I : Type} [Fintype I] [DecidableEq I] {t : ℕ}
    {R : Recipe A} (B : Bundle I t R) : GroupEnumeration B.level R.height := by
  have h := B.numbered
  rw [run,← digitProgram_build] at h
  match hd : R.digitProgram t with
  | none => rw [hd] at h; contradiction
  | some z =>
    rw [hd] at h
    have he : z.1.level = B.level := Option.some.inj h
    exact he ▸ z.2

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)
    (u : Fin b → Bits A) (v : Fin f → Bits A)

/-- Compute the mixed-radix address of every output wire. The counter
covers the complete writing pass, including the address conversions. -/
def digitOutput (t : ℕ) : Option (Counted (List Bool)) :=
  if ht : 256 ≤ t then
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k).map fun ls =>
      writeSchedule (B.digits.toGroupDigits.writeFace labels) (faceRecords B.level labels D E u v ls)
  else none


theorem digitOutput_eq (t : ℕ) (ht : 256 ≤ t) {y}
    (he : R.output ok labels D E p q m k u v t = some y) :
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    let a := Fintype.card A
    let w := Nat.clog 2 (a*(a*B.level.n))
    ∃ z, R.digitOutput ok labels D E p q m k u v t = some z ∧
      z.value = y.value ∧ z.work ≤ (8*((16*R.height+25)*(w+1))+120)*(y.work+1) := by
  intro B a w
  unfold output at he
  rw [dif_pos ht] at he
  obtain ⟨ls,hls,rfl⟩ := Option.map_eq_some_iff.mp he
  unfold digitOutput
  rw [dif_pos ht]
  exact ⟨_,congrArg (Option.map fun l => writeSchedule (B.digits.toGroupDigits.writeFace labels)
    (faceRecords B.level labels D E u v l)) hls,
    B.digits.toGroupDigits.schedule_digits labels (faceRecords B.level labels D E u v ls)⟩

def digitConstant (c h : ℕ) := (16*(16*h+25)+120)*(c+1)

theorem digit_bound {c h n x : ℕ} (hn : 0 < n) (hx : x ≤ c*n*(1+Nat.log 2 n)^2) :
    (8*((16*h+25)*(Nat.clog 2 n+1))+120)*(x+1) ≤
      digitConstant c h*n*(1+Nat.log 2 n)^3 := by
  let L := 1+Nat.log 2 n
  have hL : 1 ≤ L := Nat.le_add_right _ _
  have hc : Nat.clog 2 n+1 ≤ 2*L := by
    have : Nat.clog 2 n ≤ Nat.log 2 n+1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
    unfold L
    omega
  have hy : x+1 ≤ c*n*L^2+n*L^2 := Nat.add_le_add hx (Nat.mul_pos hn (pow_pos hL _))
  calc
    _ ≤ (8*((16*h+25)*(2*L))+120*L)*(c*n*L^2+n*L^2) :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))
        (Nat.le_mul_of_pos_right _ hL)) hy
    _ = _ := by unfold digitConstant L; ring

theorem digitOutput_bound (t : ℕ) (ht : 256 ≤ t)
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
    ∃ y z, R.output ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some y ∧
      R.digitOutput ok labels D E p q m k (fun i => (U i).val) (fun i => (V i).val) t = some z ∧
      z.value = y.value ∧
      z.work ≤ digitConstant (streamConstant r b f a (R.height-1)) R.height*n*(1+Nat.log 2 n)^3 := by
  intro B
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  intro W hw hp hs a n
  obtain ⟨y,hy,hb⟩ := R.serialization_bound ok labels D E p q m k t ht U V ha W hw hp hs
  obtain ⟨z,hz,he,hc⟩ := R.digitOutput_eq ok labels D E p q m k _ _ t ht hy
  have hn : 0 < B.level.n := Nat.zero_lt_of_lt (B.level.order.symm B.level.ops.unit).isLt
  exact ⟨y,z,hy,hz,he,hc.trans (digit_bound (Nat.mul_pos ha (Nat.mul_pos ha hn)) hb)⟩

end QLDPCEncoding.AddressLevel.Recipe
