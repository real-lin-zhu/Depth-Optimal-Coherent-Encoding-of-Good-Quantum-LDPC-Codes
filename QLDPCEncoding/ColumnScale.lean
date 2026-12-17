import QLDPCEncoding.KernelProgram
import QLDPCEncoding.NumericConstants
import QLDPCEncoding.LogarithmicRows

namespace QLDPCEncoding.AddressLevel
open InverseListing Polynomial

/-- Setup and the group operation charges required by the coefficient pass.
The number of translation terms is uniformly bounded by the local data. -/
theorem Recipe.coefficientLimit {A : Type} (R : Recipe A) (terms : ℕ)
    (height : 0 < R.height) :
    ∃ C d : ℕ, ∀ t B, R.Bounded t B →
      ∃ Z, R.build t = some Z ∧ Z.level = B ∧
      ∀ len ≤ terms, ∀ m ≤ Nat.log 2 B.n,
        Z.setup+B.n*(1+m)^5*((1+4*(1+len*(32*(3*m+1+1)^2+2*Z.meter.bound+5)))+(4*Z.meter.bound+8)+1050)
          ≤ C*B.n*(1+Nat.log 2 B.n)^d := by
  obtain ⟨p,hp⟩ := R.boundedPolynomial
  let f : Polynomial ℕ := p + (1+Polynomial.X)^5*
    ((1+C 4*(1+C terms*(C 32*(C 3*Polynomial.X+1+1)^2+C 2*p+C 5)))+(C 4*p+C 8)+C 1050)
  refine ⟨f.eval 1,f.natDegree,fun t B h => ?_⟩
  obtain ⟨Z,hz,he,hw⟩ := hp t B h
  obtain ⟨Y,hy,_,hs,_⟩ := h
  rw [hz] at hy
  cases hy
  have hn : 0 < B.n := Nat.zero_lt_of_lt (B.order.symm B.ops.unit).isLt
  have hu : Z.scale ≤ Nat.log 2 B.n := Nat.le_log_of_pow_le (by decide) (hs height)
  have hmono : p.eval Z.scale ≤ p.eval (Nat.log 2 B.n) := by
    rw [eval_eq_sum_range,eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu i)
  have h₀ : Z.setup ≤ B.n * p.eval (Nat.log 2 B.n) := by
    have h₁ : Z.setup ≤ p.eval Z.scale := by omega
    exact (h₁.trans hmono).trans (Nat.le_mul_of_pos_left _ hn)
  have hb : Z.meter.bound ≤ p.eval (Nat.log 2 B.n) :=
    (show Z.meter.bound ≤ p.eval Z.scale by omega).trans hmono
  refine ⟨Z,hz,he,fun len hl m hm => ?_⟩
  apply le_trans (b := B.n*f.eval (Nat.log 2 B.n))
  · unfold f
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X]
    rw [mul_add B.n (p.eval _),← mul_assoc B.n]
    exact Nat.add_le_add h₀ (by gcongr)
  · rw [mul_comm (f.eval 1),mul_assoc]
    exact Nat.mul_le_mul_left _ (evalPowerBound _ le_rfl)

open AddressOps.Edge BinaryKernelElimination AdditiveFFT FastLine
attribute [local instance] eqX

set_option maxHeartbeats 900000 in
theorem Recipe.kernelConstantBound {A C I : Type} [Fintype I] [DecidableEq I]
    {j l a c r : ℕ} (R : Recipe (Bool × Fin (l+1) × WalkPowerLabel (Bool × Bool × A) j))
    (terms : ℕ) (height : 0 < R.height) (rows : Fin r ≃ I)
    (u : Fin a ≃ A) (w : Fin c ≃ C) (P : Matrix C A Bit) (hd : 2*c+1 ≤ a) :
    ∃ K d : ℕ, ∀ (t : ℕ) (Y : AddressLevel A) [Fintype Y.X],
      let edges := Y.edgeIndices u
      let T := basis Y.ops edges (Y.checkIndices w) Y.label P
      let B := (Y.extend u w P).paired j l
      ∀ (h : Y.ops.Lawful) (b : (binaryOps Y.ops edges T).Lawful),
      R.Bounded t B → 0 < r → r ≤ T.size →
      letI := (binaryOps Y.ops edges T).group b
      ∀ (k : ℕ) (hz : 2^(k+1) < T.size)
        (ts : List (TranslationTerm I I (Binary T.size × Y.X))), ts.length ≤ terms →
      let go := addressOrder T Y.order
      let order := finProdFinEquiv.symm.trans (rows.prodCongr go)
      let jo := cardOrder (finProdFinEquiv.symm.trans (rows.prodCongr Y.order))
      ∃ (Z : Built (Bool × Fin (l+1) × WalkPowerLabel (Bool × Bool × A) j)) (eq : Z.level = B), R.build t = some Z ∧
        let M : Meter B := eq ▸ Z.meter
        let ar : Arithmetic (Binary T.size × Y.X) := arithmetic M b
        let out := numericConstants jo order rows ar (placed Y.ops.unit ar) ts Y.n (columnWidth r Y.n T.size)
        (∃ x, out.value = some x ∧ program Y.ops edges T h b rows Y.order k hz ts =
          kernelLayers k hz (AddressOps.Edge.layout Y.ops edges T h b I) jo (maskOrder T.size)
            (WireOrder.numbered go).toVisitOrder ts x) ∧
        Z.setup+out.work ≤ K*B.n*(1+Nat.log 2 B.n)^d := by
  obtain ⟨K,d,hs⟩ := R.coefficientLimit terms height
  refine ⟨K,d,?_⟩
  intro t Y fy edges T B h b hb pr hr
  let _ := (binaryOps Y.ops edges T).group b
  intro k hz ts ht go order jo
  obtain ⟨Z,he,eq,hw⟩ := hs t B hb
  refine ⟨Z,eq,he,?_⟩
  let M : Meter B := eq ▸ Z.meter
  let ar : Arithmetic (Binary T.size × Y.X) := arithmetic M b
  have hm : M.bound = Z.meter.bound := by
    exact (show ∀ (D : AddressLevel _) (e : Z.level = D),
      (e ▸ Z.meter : Meter D).bound = Z.meter.bound from by rintro _ rfl; rfl) B eq
  have pq : 0 < Y.n := Nat.zero_lt_of_lt (Y.order.symm Y.ops.unit).isLt
  have hq : Y.n ≤ T.size := basis_lower Y u w P hd
  have hn : T.size ≤ Nat.log 2 B.n :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_right (2^T.size) pq)
  obtain ⟨ha,hcost⟩ := program_constants Y.ops edges T h b rows Y.order k hz ts pr pq hr hq ar
  obtain ⟨hc,hc'⟩ := numericConstants_spec jo order rows ar (placed Y.ops.unit ar) ts Y.n
    (columnWidth r Y.n T.size)
  obtain ⟨x,hx,hprog⟩ := ha
  refine ⟨⟨x,hc.trans hx,hprog⟩,(Nat.add_le_add_left hc' _).trans ?_⟩
  have hj : Fintype.card (I × Y.X) = r*Y.n :=
    (Fintype.card_congr (finProdFinEquiv.symm.trans (rows.prodCongr Y.order)).symm).trans
      (Fintype.card_fin _)
  have htab := transformBudget_le hr hq
  rw [← hj] at htab
  apply (Nat.add_le_add_left (Nat.add_le_add hcost htab) _).trans
  rw [show ar.limit = Z.meter.bound from hm,← Nat.mul_add]
  exact le_trans (le_of_eq (by
    rw [Nat.add_assoc _ 1000 50]
    rfl)) (hw ts.length ht T.size hn)

end QLDPCEncoding.AddressLevel
