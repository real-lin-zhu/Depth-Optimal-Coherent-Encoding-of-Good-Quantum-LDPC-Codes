import QLDPCEncoding.MeteredRows
import QLDPCEncoding.CheckStreams

namespace QLDPCEncoding.AddressLevel
open OrderedNativeChecks Polynomial
variable {A C D : Type} {a m : ℕ} (R : Recipe A) (Z : Built A)
    (labels : Fin a ≃ A) (flip : A → A)
    (order : Fin m ≃ Bool × Face C D Z.level.X)
    (sides : Bool → Bool × Bool) (u : C → Bits A) (v : D → Bits A)

def measuredStream : Counted (List Bool) := do
  let rows ← Z.meter.emit labels flip order sides u v
  writeRows (indices order (faceOrder labels Z.level) rows)

theorem measuredStream_spec
    (hc : sides = (fun h => (h,h)) ∨ sides = (fun h => (!h,h))) :
    let xs := emitRows Z.level.ops.mul Z.level.label Z.level.label flip flip
      labels labels order sides u v
    let out := measuredStream Z labels flip order sides u v
    out.value = (writeRows (indices order (faceOrder labels Z.level) xs)).value ∧
    out.work ≤ m*Meter.perRow a Z.meter.bound +
      17*(1+2*m+m*a^2*(1+Nat.clog 2 (a*(a*Z.level.n)))) := by
  intro xs out
  unfold out measuredStream
  rw [Counted.bind_value,Counted.bind_work,Meter.emit_value]
  exact ⟨rfl,Nat.add_le_add (Meter.emit_work _ _ _ _ _ _ _)
    (numberedBudget Z.level labels flip order u v sides hc).2.2.2⟩

/-- Uniform polynomial charge per row, including setup, in the
arithmetic and indexed-access model. -/
theorem Recipe.rowPolynomial (a : ℕ) :
    ∃ p : Polynomial ℕ, ∀ t B, R.Bounded t B →
    ∃ Z, R.build t = some Z ∧ Z.level = B ∧
    ∀ {C D : Type} {m : ℕ} (labels : Fin a ≃ A) (flip : A → A)
      (order : Fin m ≃ Bool × Face C D Z.level.X) (sides : Bool → Bool × Bool)
      (u : C → Bits A) (v : D → Bits A),
      (sides = (fun h => (h,h)) ∨ sides = (fun h => (!h,h))) →
      Z.setup + (measuredStream Z labels flip order sides u v).work ≤
        (m+1)*p.eval Z.scale := by
  obtain ⟨q,hq⟩ := R.boundedPolynomial
  let p : Polynomial ℕ := q +
    (Polynomial.C (2*a+2)+Polynomial.C (a^2)*(Polynomial.C 4*q)+Polynomial.C (a^2*4)) +
    Polynomial.C 17*(Polynomial.C 3+Polynomial.C (a^2)*
      (Polynomial.C (1+(a+a))+Polynomial.C R.factor*Polynomial.X))
  refine ⟨p,fun t B h => ?_⟩
  obtain ⟨Y,hY,he,hw⟩ := hq t B h
  refine ⟨Y,hY,he,?_⟩
  intro C D m labels flip order sides u v hc
  have hs : Y.setup ≤ q.eval Y.scale := by omega
  have hb : Y.meter.bound ≤ q.eval Y.scale := by omega
  have hwidth := R.faceWidth hY a
  apply (Nat.add_le_add hs (measuredStream_spec Y labels flip order sides u v hc).2).trans
  have hr : Meter.perRow a Y.meter.bound ≤ Meter.perRow a (q.eval Y.scale) := by
    unfold Meter.perRow
    gcongr
  apply (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left m hr)
    (Nat.mul_le_mul_left 17 (Nat.add_le_add_left
      (Nat.mul_le_mul_left (m*a^2) (Nat.add_le_add_left hwidth 1)) (1+2*m)))) _).trans
  simp only [p,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  unfold Meter.perRow
  nlinarith

end QLDPCEncoding.AddressLevel
