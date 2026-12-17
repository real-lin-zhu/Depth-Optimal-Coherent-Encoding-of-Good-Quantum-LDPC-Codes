import QLDPCEncoding.FirstExtension

namespace QLDPCEncoding.FastLine
open DegreeCorrection
noncomputable section

def allowance (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k+1 => d + factor (allowance d k)

def Stage (I : Type) [Fintype I] [DecidableEq I] (d k : ℕ)
    (G : Type) [Group G] [Fintype G] : Prop :=
  ∃ m f : ℕ, 2^256 ≤ m ∧ m ≤ Nat.log 2 (Fintype.card G) ∧ f < m ∧
    (f:ℝ) ≤ 32768*Real.sqrt m*(Nat.clog 2 (m+2):ℝ)^3 ∧
    ∀ [DecidableEq G] (M : (Matrix I I (MonoidAlgebra Bit G))ˣ), reduce I G M.val = 1 →
      (translationTerms M.val).length ≤ d →
      Realized M k (factor (allowance d k)*(Fintype.card I*Fintype.card G*f))
        (factor (allowance d k)*m)

def Ready (I : Type) [Fintype I] [DecidableEq I] (d k : ℕ)
    (H : Type) [Group H] [Fintype H] : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (E : Subgroup G) [E.Normal],
    (∀ g : E, g^2 = 1) → ((G ⧸ E) ≃* H) →
    Fintype.card H ≤ Nat.log 2 (Fintype.card G) → Stage I d k G

variable {I G H : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Group G] [Fintype G] [Group H] [Fintype H]

def threshold (I : Type) [Fintype I] := 2*(2^256+2*Fintype.card I)

theorem geometry (E : Subgroup G) [E.Normal] (two : ∀ g : E, g^2 = 1)
    (e : (G ⧸ E) ≃* H) (hh : Fintype.card H ≤ Nat.log 2 (Fintype.card G))
    (h : threshold I ≤ Fintype.card H) :
    ∃ m : ℕ, Nat.card E = 2^m ∧ 2^256 ≤ m ∧ 2*Fintype.card I ≤ m ∧
      Fintype.card H ≤ 2*m ∧ m ≤ Nat.log 2 (Fintype.card G) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht : IsPGroup 2 E := fun g => ⟨1,by simpa using two g⟩
  obtain ⟨m,hm⟩ := ht.exists_card_eq
  have he : Fintype.card G = Fintype.card H * 2^m := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← hm,
      ← Nat.card_congr e.toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup E
  have lo := Nat.log_monotone (b := 2)
    (show 2^m ≤ Fintype.card G by rw [he]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos)
  rw [Nat.log_pow (by decide : 1 < 2)] at lo
  let j := Nat.log 2 (Fintype.card H)
  have hj : 2*j ≤ 2^j := by
    clear_value j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      by_cases ht : j = 0
      · subst j; decide
      omega
  have hj' : 2^j ≤ Fintype.card H := Nat.pow_log_le_self 2 Fintype.card_pos.ne'
  have hu : Fintype.card G < 2^(j+1+m) := by
    rw [he,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
  have hx := Nat.log_lt_of_lt_pow Fintype.card_pos.ne' hu
  unfold threshold at h
  exact ⟨m,hm,by omega,by omega,by omega,lo⟩

theorem seedReady (s d : ℕ) (hs : 1 ≤ s)
    (h : threshold I ≤ Fintype.card (FreeSeed.seed s)) :
    Ready I d 0 (FreeSeed.seed s) := by
  intro G _ _ E _ two e hh
  obtain ⟨m,he,hm,hr,hc,hg⟩ := geometry E two e hh h
  let _ : DecidableEq G := Classical.decEq _
  let _ : Fintype E := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at he
  obtain ⟨f,hf,hl,ha⟩ := baseCircuit E two s m d e he hs hm hc hr
  refine ⟨m,f,hm,hg,hl,hf,?_⟩
  intro inst
  have eq := Subsingleton.elim inst (Classical.decEq G)
  subst inst
  exact ha

theorem nextReady {k d : ℕ} (prev : Stage I d k H) (h : threshold I ≤ Fintype.card H) :
    Ready I d (k+1) H := by
  intro G _ _ E _ two e hh
  obtain ⟨m,he,hm,hr,hc,hg⟩ := geometry E two e hh h
  obtain ⟨u,f,_,hu,hf,_,ha⟩ := prev
  let L := Nat.clog 2 (m+2)
  obtain ⟨hl,j,hgap,hz,hs⟩ := dyadicGap m L hm rfl
  have hx : u ≤ L+1 := by
    have h₁ := (AdditiveFFT.logFacts (m := m) (L := L) rfl).1
    have h₂ := Nat.log_monotone (b := 2) (show Fintype.card H ≤ 2^(L+1) by
      rw [pow_succ]; omega)
    rw [Nat.log_pow (by decide : 1 < 2)] at h₂
    exact hu.trans h₂
  have h₃ : u ≤ 16*L^2 := by nlinarith only [hl,hx]
  have h₄ := (Nat.mul_le_mul_right (2^(j+1)) h₃).trans_lt hs
  have h₅ := (Nat.mul_le_mul_right (2^(j+1)) (show 1+f ≤ u by omega)).trans_lt h₄
  refine ⟨m,2^(j+1)*(1+f),hm,hg,by rwa [mul_comm],?_,?_⟩
  · have hc' : (1:ℝ)+f ≤ 16*L^2 := by exact_mod_cast (show 1+f ≤ 16*L^2 by omega)
    push_cast
    exact (mul_le_mul hz hc' (by positivity) (by positivity)).trans_eq (by unfold L; ring)
  intro inst M hn ht
  classical
  let _ : Fintype E := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at he
  let c := factor (allowance d k)
  let D := allowance d (k+1)
  have hd : c ≤ D := Nat.le_add_left _ _
  have hi : Fintype.card I * Fintype.card H ≤ m^2 :=
    (Nat.mul_le_mul_left _ hc).trans ((le_of_eq (by ring :
      Fintype.card I*(2*m) = 2*Fintype.card I*m)).trans ((Nat.mul_le_mul_right m hr).trans_eq
        (pow_two _).symm))
  have hy : 2^(j+1) < m := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 1+f)).trans_lt h₅
  rw [← mul_assoc (Fintype.card I*Fintype.card G)]
  apply recursiveCircuit E e two M m j D k f (c*u) he hy hgap (by unfold L at hl; omega) hi
    (ht.trans (Nat.le_add_right _ _))
  · obtain ⟨a,hb,hw,hb',ht'⟩ := ha (projectPivot E e M) (push_normalized E e M hn)
      ((support_project E e M).trans ht)
    exact ⟨a,hb,hw,hb'.trans (by rw [← mul_assoc]; gcongr),ht'⟩
  · rw [mul_left_comm,mul_comm _ u]
    exact Nat.mul_le_mul hd h₄.le

end
end QLDPCEncoding.FastLine
