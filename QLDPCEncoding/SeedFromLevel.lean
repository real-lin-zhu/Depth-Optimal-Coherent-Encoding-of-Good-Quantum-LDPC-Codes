import QLDPCEncoding.SeedTable

namespace QLDPCEncoding.FreeSeed.Arithmetic
open ExpandingTowerLevel

/-- The fixed data are nine lists of monomials for each generator.
These lists do not depend on the truncation level. -/
abbrev Fixed := Index → Index → List Word

noncomputable def support (M : Mat) : Fixed := fun i j => (M i j).coeff.support.toList

local instance : DecidableEq Word := fun x y =>
  decidable_of_iff (x.toList = y.toList) FreeMonoid.toList.injective.eq_iff

def coefficient (s : ℕ) (f : Fixed) (p : Address) : Counted Bit :=
  let l := f p.1 p.2.1
  ⟨if p.2.2 ∈ l then 1 else 0,l.length*(s+2)+1⟩

def record (s : ℕ) (f : Fixed) := Counted.scan (addresses s) (coefficient s f)

theorem record_value (s : ℕ) (M : Mat) :
    (record s (support M)).value = pack s (coefficients M) := by
  rw [record,Counted.scan_value,pack]
  apply List.map_congr_left
  rintro ⟨i,j,w⟩ _
  simp only [coefficient,support,Finset.mem_toList,Finsupp.mem_support_iff,coefficients]
  exact (show ∀ a : Bit, (if a ≠ 0 then 1 else 0) = a by decide) _

def width (f : Fixed) : ℕ :=
  Finset.univ.sup fun p : Index × Index => (f p.1 p.2).length

theorem record_work (s : ℕ) (f : Fixed) :
    (record s f).work ≤ 9*(words s).length*(width f*(s+2)+1) := by
  have hl := length_pack s (unpack s [])
  rw [pack,List.length_map] at hl
  rw [← hl]
  apply Counted.scan_work_le
  rintro ⟨i,j,w⟩ _
  have h : (f i j).length ≤ width f :=
    Finset.le_sup (f := fun p : Index × Index => (f p.1 p.2).length) (Finset.mem_univ (i,j))
  dsimp only [coefficient]
  gcongr

def fromLevel (generators : List Fixed) (identity : Fixed) (t : ℕ) :
    Option (Counted (List Record × List (List ℕ))) := do
  let a := Counted.scan generators (record (t+2))
  let e := record (t+2) identity
  let z ← buildTable (t+2) a.value e.value
  return ⟨z.value,a.work+e.work+z.work⟩

def dataWidth (generators : List Fixed) (identity : Fixed) : ℕ :=
  (generators.map width).sum + width identity

theorem data_work (s : ℕ) (gs : List Fixed) (e : Fixed) :
    (Counted.scan gs (record s)).work + (record s e).work ≤
      (gs.length+1)*(9*(words s).length*(dataWidth gs e*(s+2)+1)) := by
  let b := 9*(words s).length*(dataWidth gs e*(s+2)+1)
  have hg : (Counted.scan gs (record s)).work ≤ gs.length*b := by
    apply Counted.scan_work_le
    intro f hf
    have hh : width f ≤ dataWidth gs e := by
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hf)
    apply (record_work _ _).trans
    unfold b
    gcongr
  rw [Nat.succ_mul]
  apply Nat.add_le_add hg
  apply (record_work _ _).trans
  have hh : width e ≤ dataWidth gs e := Nat.le_add_left _ _
  gcongr

theorem fromLevel_spec {I : Type} {r : ℕ} (u : I → Γ) (order : Fin r ≃ I)
    (inv : Equiv.Perm I) (hi : ∀ i, u (inv i) = (u i)⁻¹)
    {κ : ℝ} (hk : 0 < κ) (hd : Displacement u κ) :
    let gs := (List.finRange r).map (fun i => support (u (order i)).val.val)
    let e := support 1
    let d := dataWidth gs e
    ∀ t : ℕ, let m := t+2
             let n := Fintype.card (seed m)
             let h := Nat.log 2 n + 2
             ∃ z, fromLevel gs e t = some z ∧
               z.value.1.Nodup ∧ (∀ x, x ∈ z.value.1 ↔ ∃ g : seed m, code g = x) ∧
               z.value.1.length = n ∧ TableSpec m z.value.1 z.value.2 ∧
               z.work ≤ (r+1)*(9*h*(d*(h+2)+1)) + (n*stepBudget n r + tableBudget n) := by
  intro gs e d t m n h
  obtain ⟨z,hz,hn,ha,hl,ht,hw⟩ := seedTable u order inv hi hk hd t
  have he : buildTable m (Counted.scan gs (record m)).value (record m e).value = some z := by
    simpa only [gs,e,Counted.scan_value,List.map_map,Function.comp_def,record_value] using hz
  have hcost := data_work m gs e
  have hlen : gs.length = r := by simp [gs]
  rw [hlen] at hcost
  have hm : (words m).length ≤ h := by
    unfold h n
    have := length_words m
    have := size m (by unfold m; omega)
    omega
  have hmh : m ≤ h := by
    have hpow : m < 2^m := Nat.lt_two_pow_self
    have := length_words m
    omega
  refine ⟨⟨z.value, (Counted.scan gs (record m)).work+(record m e).work+z.work⟩,
    ?_,hn,ha,hl,ht,Nat.add_le_add (hcost.trans ?_) hw⟩
  · dsimp only [fromLevel]
    unfold m at he
    rw [he]
    rfl
  · unfold d
    gcongr

end QLDPCEncoding.FreeSeed.Arithmetic
