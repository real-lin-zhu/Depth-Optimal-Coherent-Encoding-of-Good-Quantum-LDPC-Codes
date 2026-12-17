import QLDPCEncoding.QuotientCircuit
import QLDPCEncoding.DyadicGap

namespace QLDPCEncoding.FastLine
open DegreeCorrection
noncomputable section

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Nonempty I] (E : Subgroup G) [E.Normal]
local instance lineQuotientFintype : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance lineQuotientEquality : DecidableEq (G ⧸ E) := Classical.decEq _
local instance lineKernelFintype : Fintype E := Fintype.ofFinite _
local notation "R" => I × (G ⧸ E)

theorem enoughWork (c : ℕ) : c ≤ workFactor 80 c := by
  induction c with
  | zero => exact Nat.zero_le _
  | succ c ih => rw [workFactor]; omega

/- Theorem 3. The first premise concerns the projected group-algebra
matrix. The second can use an arbitrary clean adder, with its own linear
space constant c. Neither the adder nor its workspace has to come from
an earlier extension in our construction. -/
set_option maxHeartbeats 2000000 in
theorem lineInversion (two : ∀ g : E, g^2 = 1) (hG : IsPGroup 2 G)
    (U : Matrix I I (MonoidAlgebra Bit G)) (hn : reduce I G U = 1)
    (m d : ℕ) (hm : 2^256 ≤ m) (hcard : Nat.card E = 2^m)
    (hr : Fintype.card R ≤ m^2) (hs : (translationTerms U).length ≤ d) :
    let n := Fintype.card I*Fintype.card G
    let h := Fintype.card (G ⧸ E)
    let L := Nat.clog 2 (m+2)
    let V := (quotientAlgebra E).toRingHom.mapMatrix U
    ∃ (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (z : ℕ), M.val = U ∧
      (z:ℝ) ≤ 2048*Real.sqrt m*L ∧
      (∀ j : ℕ, V^(2^j : ℕ) = 1 → 2^j ≤ 16*L^2 →
        Realized M 0 (factor d*(n*(2^j*z))) (factor d*m)) ∧
      (∀ (B : Matrix I I (MonoidAlgebra Bit (G ⧸ E))) (b : Cost) (c f : ℕ),
        V * B = 1 → Implements (regularLine B) b → b.work ≤ c*Fintype.card R →
        b.gates ≤ d*Fintype.card R*f → b.depth ≤ d*Nat.log 2 h →
        Realized M (c+1) (factor d*(n*z*(1+f))) (factor d*m)) := by
  intro n h L V
  have hu : IsUnit U := by
    apply (isUnit_iff_isUnit_augmentation hG U).mpr
    change IsUnit (reduce I G U)
    rw [hn]
    exact isUnit_one
  let M := hu.unit
  obtain ⟨hl,k,hgap,hz,hz'⟩ := dyadicGap m L hm rfl
  have hsmall : 2^(k+1) < m := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*L^2)).trans_lt hz'
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨hfirst,hnext⟩ := realizedKernel E two M m k d hcard hsmall hgap
    (by unfold L at hl; omega) hr hs
  refine ⟨M,2^(k+1),rfl,by exact_mod_cast hz,?_,?_⟩
  · intro j hv hj
    apply hfirst j _ ((Nat.mul_le_mul_right _ hj).trans hz'.le)
    change (expandedRegular E U).map (augmentation (E := E)) ^ (2^j : ℕ) = 1
    rw [reduced_expandedRegular,← map_pow,← map_pow,hv,map_one,map_one]
  · intro B b c f hB hb hw hg hd
    let e := MulEquiv.refl (G ⧸ E)
    let P := projectPivot E e M
    have he : P.val = V := rfl
    have hb' : B = (P⁻¹).val := by
      rw [← he] at hB
      calc
        B = (P⁻¹).val*(P.val*B) := by rw [← mul_assoc,Units.inv_mul,one_mul]
        _ = _ := by rw [hB,mul_one]
    rw [hb'] at hb
    refine hnext _ b c f ?_ (projectedInverse E e M b hb)
      (hw.trans (Nat.mul_le_mul_right _ (enoughWork c))) hg ?_
    · let F := (augmentation (E := E)).toRingHom.mapMatrix.comp (expandedRegular (I := I) E)
      change F M.val * F (M⁻¹).val = 1
      rw [← map_mul,Units.mul_inv,map_one]
    · have h₁ : h ≤ m^2 := by
        rw [Fintype.card_prod] at hr
        exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hr
      have h₂ : m ≤ 2^L := (Nat.le_add_right _ 2).trans (AdditiveFFT.logFacts rfl).1
      have h₃ := Nat.log_monotone (b := 2) (h₁.trans (Nat.pow_le_pow_left h₂ 2))
      rw [← pow_mul,Nat.log_pow (by decide : 1 < 2)] at h₃
      have h₄ : Nat.log 2 h ≤ 16*L^2 := by nlinarith only [h₃,hl]
      apply (Nat.mul_le_mul_left (2^(k+1)) hd).trans
      rw [mul_left_comm,mul_comm _ (Nat.log 2 h)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h₄).trans hz'.le)

end
end QLDPCEncoding.FastLine
