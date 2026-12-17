import QLDPCEncoding.SeedGap
import QLDPCEncoding.Counted

namespace QLDPCEncoding.SeedEnumeration
variable {G I : Type} [Group G] [DecidableEq G]

/-- Grow in generator order and retain last occurrences. -/
def step (v : List G) (xs : List G) : List G :=
  (xs ++ xs.flatMap (fun x => v.map (x * ·))).dedup

theorem subset (v xs : List G) : xs.toFinset ⊆ (step v xs).toFinset := by
  intro x hx
  simp only [List.mem_toFinset,step,List.mem_dedup,List.mem_append]
  exact Or.inl (List.mem_toFinset.mp hx)

theorem strict [Fintype G] (v xs : List G) (h : xs.toFinset ≠ (step v xs).toFinset) :
    Fintype.card G - (step v xs).toFinset.card < Fintype.card G - xs.toFinset.card := by
  have h₁ := Finset.card_lt_card (show xs.toFinset ⊂ (step v xs).toFinset from
    ⟨subset v xs,fun h' => h (Finset.Subset.antisymm (subset v xs) h')⟩)
  have h₂ := Finset.card_le_univ (step v xs).toFinset
  omega

/-- A round with at most b candidates uses at most b products and
two quadratic scans for deduplication and the fixed point test. -/
def charge (v xs : List G) :=
  let b := xs.length*(1+v.length)
  b+2*b*b

def enumerate [Fintype G] (v xs : List G) : Counted (List G) :=
  if _h : xs.toFinset = (step v xs).toFinset then ⟨xs,charge v xs⟩
  else
    let z := enumerate v (step v xs)
    ⟨z.value,charge v xs + z.work⟩
termination_by Fintype.card G - xs.toFinset.card
decreasing_by apply strict; assumption

theorem stable [Fintype G] (v xs : List G) (hx : xs.Nodup) :
    let z := enumerate v xs
    let b := Fintype.card G*(1+v.length)
    z.value.Nodup ∧ xs.toFinset ⊆ z.value.toFinset ∧
      z.value.toFinset = (step v z.value).toFinset ∧
      z.work ≤ (Fintype.card G - xs.toFinset.card + 1)*(b+2*b*b) := by
  intro z b
  have hl : xs.length ≤ Fintype.card G := by
    simpa [List.toFinset_card_of_nodup hx] using Finset.card_le_univ xs.toFinset
  have hb : charge v xs ≤ b+2*b*b := by dsimp [charge,b]; gcongr
  unfold z
  rw [enumerate]
  split
  · rename_i h
    exact ⟨hx,Finset.Subset.refl _,h,hb.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  · rename_i h
    obtain ⟨hn,hs,he,hw⟩ := stable v (step v xs) (List.nodup_dedup _)
    refine ⟨hn,Finset.Subset.trans (subset v xs) hs,he,?_⟩
    apply (Nat.add_le_add hb hw).trans
    unfold b
    rw [Nat.add_comm (_ + 2*_ * _) (_ * _),← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (strict v xs h))
termination_by Fintype.card G - xs.toFinset.card
decreasing_by apply strict; assumption

/-- A fixed point of the scan contains the whole group by displacement.
The generators are supplied as a list and the scan needs no group order. -/
theorem complete [Fintype G] (v : List G) (s : I → G) (hs : ∀ i, s i ∈ v)
    (hi : ∀ i, (s i)⁻¹ ∈ v) {κ : ℝ} (hk : 0 < κ)
    (hd : ∀ f : G → ℝ, (∑ x, f x) = 0 → ∃ i,
      κ^2 * sumSquares f ≤ squareDisplacement (Equiv.mulRight (s i)) f) :
    let z := enumerate v [1]
    let b := Fintype.card G*(1+v.length)
    z.value.Nodup ∧ (∀ x : G, x ∈ z.value) ∧ z.work ≤ Fintype.card G*(b+2*b*b) := by
  intro z b
  obtain ⟨hn,hsub,he,hw⟩ := stable v [1] (by simp)
  refine ⟨hn,?_,?_⟩
  · have one : (1:G) ∈ z.value := List.mem_toFinset.mp (hsub (by simp))
    have close (x y : G) (hx : x ∈ z.value) (hy : y ∈ v) : x*y ∈ z.value := by
      apply List.mem_toFinset.mp
      unfold z
      rw [he]
      exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)))
    let u := fun x : G => if x ∈ z.value then (1:ℝ) else 0
    let c := (∑ x, u x)/(Fintype.card G:ℝ)
    let f := fun x => u x - c
    have hf : (∑ x, f x) = 0 := by
      simp [f,Finset.sum_sub_distrib,c,mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := G)).ne' : (Fintype.card G:ℝ) ≠ 0)]
    obtain ⟨i,h⟩ := hd f hf
    have hinv (x : G) : x*s i ∈ z.value ↔ x ∈ z.value :=
      ⟨fun hx => by simpa using close _ _ hx (hi i),fun hx => close _ _ hx (hs i)⟩
    have hz : squareDisplacement (Equiv.mulRight (s i)) f = 0 := by
      simp [squareDisplacement,sumSquares,f,u,hinv]
    rw [hz] at h
    have hzero (x : G) : f x = 0 := by
      have hx : f x ^ 2 ≤ sumSquares f :=
        Finset.single_le_sum (f := fun y => f y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      have hh := nonpos_of_mul_nonpos_right h (sq_pos_of_pos hk)
      nlinarith
    intro x
    by_contra hx
    have hv := (hzero x).trans (hzero 1).symm
    simp [f,u,hx,one] at hv
    linarith
  · have hc : Fintype.card G - 1 + 1 = Fintype.card G := Nat.sub_add_cancel Fintype.card_pos
    simpa [z,b,hc] using hw

open FreeSeed ExpandingTowerLevel in
theorem seedOrder {r : ℕ} (u : I → Γ) (order : Fin r ≃ I) (inv : Equiv.Perm I)
    (hi : ∀ i, u (inv i) = (u i)⁻¹) {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ)
    (t : ℕ) [DecidableEq (seed (t+2))] :
    let v := (List.finRange r).map fun i => project (t+2) (u (order i))
    let z := enumerate v [1]
    let n := Fintype.card (seed (t+2))
    let b := n*(1+r)
    z.value.Nodup ∧ (∀ x, x ∈ z.value) ∧ z.work ≤ n*(b+2*b*b) := by
  intro v z n b
  have hv (i : I) : project (t+2) (u i) ∈ v :=
    List.mem_map.mpr ⟨order.symm i, by simp, by simp⟩
  have hinv (i : I) : (project (t+2) (u i))⁻¹ ∈ v := by
    simpa only [hi,map_inv] using hv (inv i)
  simpa only [v,z,n,b,List.length_map,List.length_finRange] using
    complete v _ hv hinv hk (hd t)

end QLDPCEncoding.SeedEnumeration
