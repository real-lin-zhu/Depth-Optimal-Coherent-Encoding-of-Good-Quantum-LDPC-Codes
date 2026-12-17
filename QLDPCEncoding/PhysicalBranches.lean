import QLDPCEncoding.RelabelRows

namespace QLDPCEncoding.FastLine
open TailProjection DegreeCorrection
variable {I G A K : Type} [Fintype G] [Fintype I] [Fintype A] [Fintype K]
  [DecidableEq G] [DecidableEq I] [DecidableEq A] [DecidableEq K]

def physicalSeed (e : A × K ≃ I × G) (o : VisitOrder (A × K))
    (a : TailImage (I × G)) (l h : TailImage (A × K)) (j k : ℕ) :=
  relabelRows e (seedRows o (relabelRows e.symm a) l h j k)

def physicalStep (e : A × K ≃ I × G) (o : VisitOrder (A × K)) (ko : VisitOrder K)
    (a : TailImage (I × G)) (l h : TailImage (A × K)) (b : TailImage A) (k : ℕ) :=
  relabelRows e (recursiveRows o (relabelRows e.symm a) l h (columns ko b) k)

noncomputable section
variable [Group G] [Group K]

set_option maxHeartbeats 1200000 in
theorem physicalBranches (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (a₀ k : ℕ)
    (e : A × K ≃ I × G) (U : (Matrix A A (MonoidAlgebra Bit K))ˣ)
    (he : ∀ x p, regularLine M.val x (e p) = regularLine U.val (x ∘ e) p)
    (hi : ∀ x p, regularLine (M⁻¹).val x (e p) = regularLine (U⁻¹).val (x ∘ e) p)
    (o : VisitOrder (A × K)) (ko : VisitOrder K)
    (a : TailImage (I × G)) (ha : Issued a (regularLine M.val) (sparseCost M.val))
    (L H : Module.End Bit (Line A K))
    (hl : ∀ x, x + L x ∈ degree A K a₀)
    (hh : ∀ x ∈ degree A K (a₀ + 2^(k+1)), H x = x)
    {l h : Cost} {c d : TailImage (A × K)}
    (cl : Issued c (restricted U L) l)
    (ch : Issued d (restricted U H) h) :
    let n := Fintype.card (A × K)
    let z := 2^(k+1)
    let u := sparseCost M.val
    let D := reduce A K U.val
    (∀ j : ℕ, D ^ (2 ^ j : ℕ) = 1 →
      Issued (physicalSeed e o a c d j k) (regularLine (M⁻¹).val)
        (correctionCost n u l (u.power n (2^j*z)) h)) ∧
    (∀ (B : Matrix A A Bit) (b : Cost) (r : TailImage A), D * B = 1 → Issued r B.mulVecLin b →
      let v : Cost := ⟨Fintype.card K*b.gates,b.depth,Fintype.card K*b.work⟩
      Issued (physicalStep e o ko a c d r k) (regularLine (M⁻¹).val)
        (correctionCost n u l (((v.thenDo u n).power n z).thenDo v n) h)) := by
  intro n z u D
  let F := degree A K
  have hc : Issued (relabelRows e.symm a) (regularLineUnit U).toLinearMap u := by
    apply ha.renumber
    intro x i
    have h := he (x ∘ e.symm) (e.symm i)
    have hx : (x ∘ e.symm) ∘ e = x := by funext p; simp
    change regularLine M.val _ (e (e.symm i)) = regularLine _ ((x ∘ e.symm) ∘ e) _ at h
    rw [hx,e.apply_symm_apply] at h
    exact h.symm
  have low : ∀ x, x + regularLineUnit U (restricted U L x) ∈ F a₀ := lowSolve U _ L hl
  have high : ∀ x ∈ F (a₀ + 2^(k+1)), restricted U H x = (regularLineUnit U).symm x :=
    highSolve U _ H hh
  obtain ⟨first,next⟩ := generatedBranches o F (regularLineUnit U) (restricted U L)
    (restricted U H) a₀ low hc cl ch k high
  have back {r : TailImage (A × K)} {cost : Cost}
      (hr : Issued r (regularLineUnit U).symm.toLinearMap cost) :
      Issued (relabelRows e r) (regularLine (M⁻¹).val) cost :=
    hr.renumber e _ hi
  constructor
  · intro j hj
    exact back (first j (seedResidual U.val _ hj))
  · intro B b r hb hr v
    exact back (next _ _ _ (issuedColumns ko B hr) (liftedResidual U.val B hb))

end
end QLDPCEncoding.FastLine
