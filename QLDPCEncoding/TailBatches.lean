import QLDPCEncoding.TailBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace QLDPCEncoding.TailEvaluation
noncomputable section
variable {α : Type} (w : α → ℝ) (cap : ℝ)

def mass (l : List α) := (l.map w).sum

@[simp] theorem mass_nil : mass w [] = 0 := rfl
@[simp] theorem mass_cons (x : α) (l : List α) :
    mass w (x::l) = w x + mass w l := by simp [mass]

theorem mass_nonneg (hw : ∀ x, 0 ≤ w x) (l : List α) : 0 ≤ mass w l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => rw [mass_cons]; exact add_nonneg (hw x) ih

/-- Next-fit packing, processing the list from the right. -/
def pack : List α → List (List α)
  | [] => []
  | x::l => match pack l with
    | [] => [[x]]
    | b::bs => if w x + mass w b ≤ cap then (x::b)::bs else [x]::b::bs

theorem pack_flatten (l : List α) : (pack w cap l).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pack]
    cases h : pack w cap l with
    | nil => rw [h] at ih; simp [← ih]
    | cons b bs =>
      rw [h,List.flatten_cons] at ih
      dsimp only
      split <;> simp [ih]

/-- All completed batches occupy more than half the available space. -/
def Fits : List (List α) → Prop
  | [] => True
  | b::bs => mass w b ≤ cap ∧ ∀ c ∈ bs, cap < 2 * mass w c ∧ mass w c ≤ cap

theorem pack_fits (hc : 0 ≤ cap) (l : List α) (small : ∀ x ∈ l, 2 * w x ≤ cap) :
    Fits w cap (pack w cap l) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp small
    specialize ih hl
    rw [pack]
    cases h : pack w cap l with
    | nil =>
      simp only [Fits,mass_cons,mass_nil,add_zero]
      exact ⟨by linarith,by simp⟩
    | cons b bs =>
      rw [h,Fits] at ih
      dsimp only
      split
      · rename_i hp
        exact ⟨by rw [mass_cons]; exact hp,ih.2⟩
      · rename_i hp
        refine ⟨by rw [mass_cons,mass_nil]; linarith,?_⟩
        intro c hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨by linarith,ih.1⟩
        · exact ih.2 c hmem

theorem batchCount (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ cap)
    (l : List α) (small : ∀ x ∈ l, 2 * w x ≤ cap) :
    cap * (pack w cap l).length ≤ cap + 2 * mass w l := by
  have aux (bs : List (List α)) (h : ∀ b ∈ bs, cap < 2 * mass w b) :
      cap * bs.length ≤ 2 * mass w bs.flatten := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨hb,hs⟩ := List.forall_mem_cons.mp h
      have hm : mass w (b::bs).flatten = mass w b + mass w bs.flatten := by simp [mass]
      rw [hm,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [ih hs]
  have hf := pack_fits w cap hc l small
  have he := pack_flatten w cap l
  cases h : pack w cap l with
  | nil => simp; exact add_nonneg hc (mul_nonneg (by norm_num) (mass_nonneg w hw l))
  | cons b bs =>
    rw [h,Fits] at hf
    rw [h] at he
    have hm : mass w l = mass w b + mass w bs.flatten := by rw [← he]; simp [mass]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,hm]
    linarith [aux bs (fun c hc => (hf.2 c hc).1),mass_nonneg w hw b]

theorem totalBatches (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ cap)
    (roots : List (List α)) (small : ∀ x ∈ roots.flatten, 2 * w x ≤ cap) :
    cap * (roots.flatMap (pack w cap)).length ≤
      cap * roots.length + 2 * mass w roots.flatten := by
  induction roots with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatten_cons] at small
    have h := batchCount w cap hw hc l (fun x hx => small x (List.mem_append_left _ hx))
    specialize ih (fun x hx => small x (List.mem_append_right _ hx))
    have hm : mass w (l::ls).flatten = mass w l + mass w ls.flatten := by simp [mass]
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,hm]
    linarith

/-- The boundary list is ordered from the initial slice down to the
last reserved level. Each interval shrinks by at least a factor of two. -/
def Reserved : ℝ → List (List α) → Prop
  | _, [] => True
  | q, b::bs => mass w b ≤ q ∧ Reserved (mass w b / 2) bs

theorem reservedMass (hw : ∀ x, 0 ≤ w x) {q : ℝ} (hq : 0 ≤ q)
    (roots : List (List α)) (hr : Reserved w q roots) :
    mass w roots.flatten ≤ 2*q := by
  induction roots generalizing q with
  | nil => simp; linarith
  | cons l ls ih =>
    rw [Reserved] at hr
    have hm : mass w (l::ls).flatten = mass w l + mass w ls.flatten := by simp [mass]
    rw [hm]
    linarith [hr.1,ih (div_nonneg (mass_nonneg w hw l) (by norm_num)) hr.2]

theorem intervalDecay (δ : ℝ) (hδ : 0 < δ) (hd : 2*δ ≤ 1)
    (B : ℕ) (hb : 1 ≤ δ * B) (V : ℕ → ℝ) (hv : ∀ j, 0 ≤ V j)
    (step : ∀ j, V (j+1) ≤ (1-2*δ) * V j) (j : ℕ) :
    V (j+B) ≤ V j / 2 := by
  have hpow (k : ℕ) : V (j+k) ≤ (1-2*δ)^k * V j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (step (j+k)).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  have h : (1-2*δ)^B ≤ 1/2 := by
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ 1-2*δ)
      (show 1-2*δ ≤ Real.exp (-2*δ) by linarith [Real.add_one_le_exp (-2*δ)]) B
    rw [← Real.exp_nat_mul,show (B : ℝ) * (-2*δ) = -(2*(δ*B)) by ring,Real.exp_neg] at he
    exact he.trans ((inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by norm_num; linarith [Real.add_one_le_exp (2*(δ*B))]))
  exact (hpow B).trans (by linarith [mul_le_mul_of_nonneg_right h (hv j)])

/-- E.11 with explicit constants. B is the interval length and J is
the split limit. A combine level costs at most L² depth units. -/
theorem batchDepth (hw : ∀ x, 0 ≤ w x) (roots : List (List α))
    {q δ L m : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hl : 1 ≤ L) (hm : (L^2)^2 ≤ m) (gap : L^2 ≤ m * δ^2)
    (hr : Reserved w q roots) (small : ∀ x ∈ roots.flatten, 2*w x ≤ δ*q)
    (B J : ℕ) (hb : δ * B ≤ 1 + δ) (hj : δ * J ≤ 4*L + δ)
    (hn : B * roots.length ≤ J + B) :
    (B : ℝ) * (roots.flatMap (pack w (δ*q))).length * L^2 ≤ 15*m := by
  let n : ℝ := (roots.flatMap (pack w (δ*q))).length
  have hc := totalBatches w _ hw (mul_pos hδ hq).le roots small
  have hc' : δ * n ≤ δ * roots.length + 4 := by
    apply le_of_mul_le_mul_right _ hq
    unfold n
    linarith [reservedMass w hw hq.le roots hr]
  have hn' : (B : ℝ) * roots.length ≤ J + (B : ℝ) := by exact_mod_cast hn
  have hsteps : δ * (B*n) ≤ 7*L + 4*B := by
    linarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg B),
      mul_le_mul_of_nonneg_left hn' hδ.le]
  have hp : 0 ≤ m := (sq_nonneg _).trans hm
  have hmain : L * L^2 ≤ m*δ := by
    have hsq : (L * L^2)^2 ≤ (m*δ)^2 := by
      calc
        _ = (L^2)^2 * L^2 := by ring
        _ ≤ m * (m*δ^2) := mul_le_mul hm gap (sq_nonneg _) hp
        _ = _ := by ring
    nlinarith [mul_nonneg hp hδ.le]
  change B*n*L^2 ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  linarith [mul_le_mul_of_nonneg_right hsteps (mul_nonneg hδ.le (sq_nonneg L)),
    mul_le_mul_of_nonneg_right hmain hδ.le,
    mul_le_mul_of_nonneg_right (show δ*B ≤ 2 by linarith) (sq_nonneg L)]

/-- Padding rows to blocks of s symbols adds at most one symbol per
variable. The same estimate bounds the FFT temporary array. -/
theorem paddedVolume (u v r s b Q δ : ℝ) (hu : 0 < u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hceil : u * s * b ≤ v + u*s) (hq : Q ≤ 2*u)
    (hgap : r ≤ (1/2-8*δ)*u) (hpad : r*s ≤ 6*δ*v) :
    r*s*b + v/2 ≤ (1-2*δ)*v ∧ b*Q*s ≤ 2*v+2*u*s := by
  constructor
  · apply le_of_mul_le_mul_left _ hu
    linarith [mul_le_mul_of_nonneg_left hceil hr,
      mul_le_mul_of_nonneg_right hgap hv,mul_le_mul_of_nonneg_left hpad hu.le]
  · linarith [mul_le_mul_of_nonneg_right hq (mul_nonneg hb hs)]

/-- E.8, including the full volume of the forced leaves at the cutoff. -/
theorem directVolume (V leaf : ℕ → ℝ) (q δ fraction : ℝ) (J : ℕ)
    (hq : 0 ≤ q) (h0 : V 0 ≤ q) (hf : 0 ≤ fraction)
    (hδ : 0 ≤ δ) (hd : 2*δ ≤ 1) (step : ∀ j, V (j+1) ≤ (1-2*δ)*V j)
    (he : ∀ j, leaf j ≤ fraction * V j) :
    (∑ j ∈ Finset.range J, leaf j) + V J ≤
      q * (J * fraction + Real.exp (-2*δ*J)) := by
  have h (j : ℕ) : V j ≤ q * Real.exp (-2*δ*j) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,← mul_assoc]
      apply (step j).trans
      rw [mul_comm]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (-2*δ)])
        (by linarith : 0 ≤ 1-2*δ)
        (mul_nonneg hq (Real.exp_pos _).le)
  have hd (j : ℕ) : leaf j ≤ fraction * q := by
    apply (he j).trans
    apply mul_le_mul_of_nonneg_left _ hf
    exact (h j).trans (mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))))
  have ht := Finset.sum_le_sum (s := Finset.range J) (fun j _ => hd j)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  linarith [h J]

/-- The interval length, split limit and gap of E.6 and Lemma 7.
The input list records one group of roots per interval. -/
theorem manuscriptDepth (hw : ∀ x, 0 ≤ w x) (roots : List (List α))
    {q D L m : ℝ} (hq : 0 < q) (hm : 0 < m) (hL : 1 ≤ L)
    (hlarge : (L^2)^2 ≤ m) (hD : 128 * Real.sqrt m * L ≤ D) (hmax : D ≤ m/2)
    (hr : Reserved w q roots) :
    let δ := D / (16*m)
    let B := ⌈1/δ⌉₊
    let J := ⌈4*L/δ⌉₊
    (∀ x ∈ roots.flatten, 2*w x ≤ δ*q) →
    B * roots.length ≤ J + B →
    (B : ℝ) * (roots.flatMap (pack w (δ*q))).length * L^2 ≤ 15*m ∧
      (B : ℝ) * (δ*q) ≤ 2*q ∧ 1 ≤ δ * B ∧ 4*L ≤ δ * J := by
  intro δ B J hs hn
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 16*m)).mpr (by linarith)
  have ceil (z : ℝ) (hz : 0 ≤ z) :
      z ≤ δ * ⌈z/δ⌉₊ ∧ δ * ⌈z/δ⌉₊ ≤ z + δ := by
    constructor
    · rw [mul_comm]; exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
    · have h := Nat.ceil_lt_add_one (div_nonneg hz hδ.le)
      have he := mul_le_mul_of_nonneg_right h.le hδ.le
      rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at he
      rwa [mul_comm]
  have hb := ceil 1 zero_le_one
  have hj := ceil (4*L) (by positivity)
  have gap : L^2 ≤ m*δ^2 := by
    have hs' := pow_le_pow_left₀ (by positivity : 0 ≤ 128 * Real.sqrt m * L) hD 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hm.le] at hs'
    unfold δ
    field_simp
    nlinarith [mul_nonneg hm.le (sq_nonneg L)]
  refine ⟨batchDepth w hw roots hq hδ hd hL hlarge gap hr hs B J hb.2 hj.2 hn,?_,hb.1,hj.1⟩
  have h : δ * B ≤ 2 := by exact hb.2.trans (by linarith)
  rw [← mul_assoc,mul_comm (B : ℝ)]
  exact mul_le_mul_of_nonneg_right h hq.le

end
end QLDPCEncoding.TailEvaluation
