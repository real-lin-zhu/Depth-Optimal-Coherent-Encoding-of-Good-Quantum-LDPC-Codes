import QLDPCEncoding.Factorization
import Mathlib.Tactic.Tauto

/-!
# The fixed and logical rectangles

Disjoint endpoint pivots give the X-initialized, Z-initialized and free
rectangles of Proposition 2.2.
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

def supportedOn {ι : Type*} (S : Set ι) : Submodule Bit (Bits ι) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  zero_mem' := by simp
  add_mem' hx hy := fun i hi => by simp [hx i hi, hy i hi]
  smul_mem' a _ hx := fun i hi => by simp [hx i hi]

theorem supportedOn_sup {ι : Type*} (S T : Set ι) :
    supportedOn S ⊔ supportedOn T = supportedOn (S ∪ T) := by
  classical
  ext x
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    intro i hi
    change y i + z i = 0
    rw [hy i (fun h => hi (Or.inl h)), hz i (fun h => hi (Or.inr h)), add_zero]
  · intro hx
    let y : Bits ι := fun i => if i ∈ S then x i else 0
    refine ⟨y, ?_, x - y, ?_, by abel⟩
    · intro i hi
      simp [y, hi]
    · intro i hi
      by_cases hs : i ∈ S
      · simp [y, hs]
      · have h0 := hx i (fun h => h.elim hs hi)
        simp [y, hs, h0]

variable {A B G : Type*} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B]

def selectLine (s : Finset A) : Line A G →ₗ[Bit] Line s G where
  toFun x p := x (p.1.val, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def padLine (s : Finset A) : Line s G →ₗ[Bit] Line A G where
  toFun x p := if h : p.1 ∈ s then x (⟨p.1, h⟩, p.2) else 0
  map_add' x y := by
    funext p
    by_cases h : p.1 ∈ s <;> simp [h]
  map_smul' a x := by
    funext p
    by_cases h : p.1 ∈ s <;> simp [h]

@[simp] theorem selectLine_apply (s : Finset A) (x : Line A G) (a : s) (g : G) :
    selectLine s x (a, g) = x (a.val, g) := rfl

@[simp] theorem padLine_apply (s : Finset A) (x : Line s G) (a : A) (g : G) :
    padLine s x (a, g) = if h : a ∈ s then x (⟨a, h⟩, g) else 0 := rfl

@[simp] theorem selectLine_padLine (s : Finset A) (x : Line s G) :
    selectLine s (padLine s x) = x := by
  funext ⟨a, g⟩
  simp [a.property]

theorem transpose_selectLine (s : Finset A) :
    transpose (selectLine (G := G) s) = padLine s := by
  classical
  apply transpose_eq
  intro y x
  simp only [wordPairing_apply, dotProduct, Fintype.sum_prod_type, padLine_apply, selectLine_apply]
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · rw [Finset.sum_subtype s (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro a _
    simp [a.property]
  · intro a _ ha
    simp [ha]

theorem xTerm_rectangle (s : Finset A) (t : Finset B) :
    xTerm (selectLine (G := G) s) (selectLine t) =
      supportedOn {p : Face A B G | p.1 ∈ s ∧ p.2.1 ∉ t} := by
  rw [xTerm, transpose_selectLine]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rintro ⟨a, b, g⟩ hp
    change ¬ (a ∈ s ∧ b ∉ t) at hp
    rw [leftLine_apply, padLine_apply]
    by_cases ha : a ∈ s
    · have hb : b ∈ t := by tauto
      simpa [ha] using congrFun (LinearMap.mem_ker.mp hx) (⟨a, ha⟩, ⟨b, hb⟩, g)
    · simp [ha]
  · intro hy
    refine ⟨leftLine (selectLine s) y, LinearMap.mem_ker.mpr ?_, ?_⟩
    · funext ⟨a, b, g⟩
      simpa only [rightLine_apply, leftLine_apply, selectLine_apply, Pi.zero_apply] using
        hy (a.val, b.val, g) (fun h => h.2 b.property)
    · funext ⟨a, b, g⟩
      by_cases ha : a ∈ s
      · simp [ha]
      · have hy' := hy (a, b, g) (fun h => ha h.1)
        simp [ha, hy']

theorem zTerm_rectangle (s : Finset A) (t : Finset B) :
    zTerm (selectLine (G := G) s) (selectLine t) =
      supportedOn {p : Face A B G | p.1 ∉ s ∧ p.2.1 ∈ t} := by
  rw [zTerm, transpose_selectLine]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rintro ⟨a, b, g⟩ hp
    change ¬ (a ∉ s ∧ b ∈ t) at hp
    rw [rightLine_apply, padLine_apply]
    by_cases hb : b ∈ t
    · have ha : a ∈ s := by tauto
      simpa [hb] using congrFun (LinearMap.mem_ker.mp hx) (⟨a, ha⟩, ⟨b, hb⟩, g)
    · simp [hb]
  · intro hy
    refine ⟨rightLine (selectLine t) y, LinearMap.mem_ker.mpr ?_, ?_⟩
    · funext ⟨a, b, g⟩
      simpa only [rightLine_apply, leftLine_apply, selectLine_apply, Pi.zero_apply] using
        hy (a.val, b.val, g) (fun h => h.1 a.property)
    · funext ⟨a, b, g⟩
      by_cases hb : b ∈ t
      · simp [hb]
      · have hy' := hy (a, b, g) (fun h => hb h.2)
        simp [hb, hy']

def xSites (a₀ a₁ : Finset A) (b₀ b₁ : Finset B) : Set (Face A B G) :=
  {p | (p.1 ∈ a₀ ∧ p.2.1 ∉ b₀) ∨ (p.1 ∈ a₁ ∧ p.2.1 ∉ b₁)}

def zSites (a₀ a₁ : Finset A) (b₀ b₁ : Finset B) : Set (Face A B G) :=
  {p | (p.1 ∉ a₁ ∧ p.2.1 ∈ b₀) ∨ (p.1 ∉ a₀ ∧ p.2.1 ∈ b₁)}

theorem sites_disjoint (a₀ a₁ : Finset A) (b₀ b₁ : Finset B)
    (ha : Disjoint a₀ a₁) (hb : Disjoint b₀ b₁) :
    Disjoint (xSites (G := G) a₀ a₁ b₀ b₁) (zSites a₀ a₁ b₀ b₁) := by
  rw [Set.disjoint_left]
  intro p hx hz
  simp only [xSites, zSites, Set.mem_ofPred_eq] at hx hz
  have h₁ : ¬ (p.1 ∈ a₀ ∧ p.1 ∈ a₁) :=
    fun h => Finset.disjoint_left.mp ha h.1 h.2
  have h₂ : ¬ (p.2.1 ∈ b₀ ∧ p.2.1 ∈ b₁) :=
    fun h => Finset.disjoint_left.mp hb h.1 h.2
  tauto

theorem mem_freeSites (a₀ a₁ : Finset A) (b₀ b₁ : Finset B)
    (ha : Disjoint a₀ a₁) (hb : Disjoint b₀ b₁) (p : Face A B G) :
    p ∉ xSites a₀ a₁ b₀ b₁ ∪ zSites a₀ a₁ b₀ b₁ ↔
      p.1 ∉ a₀ ∪ a₁ ∧ p.2.1 ∉ b₀ ∪ b₁ := by
  have h₁ : ¬ (p.1 ∈ a₀ ∧ p.1 ∈ a₁) :=
    fun h => Finset.disjoint_left.mp ha h.1 h.2
  have h₂ : ¬ (p.2.1 ∈ b₀ ∧ p.2.1 ∈ b₁) :=
    fun h => Finset.disjoint_left.mp hb h.1 h.2
  simp only [Set.mem_union, xSites, zSites, Set.mem_ofPred_eq, Finset.mem_union]
  tauto

/-- Each free site consists of a free label in each direction and one address. -/
def freeSiteEquiv (a₀ a₁ : Finset A) (b₀ b₁ : Finset B)
    (ha : Disjoint a₀ a₁) (hb : Disjoint b₀ b₁) :
    {p : Face A B G // p ∉ xSites a₀ a₁ b₀ b₁ ∪ zSites a₀ a₁ b₀ b₁} ≃
      (Finset.univ \ (a₀ ∪ a₁) : Finset A) × (Finset.univ \ (b₀ ∪ b₁) : Finset B) × G where
  toFun p :=
    let h := (mem_freeSites a₀ a₁ b₀ b₁ ha hb p.val).mp p.property
    (⟨p.val.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩⟩,
      ⟨p.val.2.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.2⟩⟩, p.val.2.2)
  invFun q :=
    ⟨(q.1.val, q.2.1.val, q.2.2), (mem_freeSites a₀ a₁ b₀ b₁ ha hb _).mpr
      ⟨(Finset.mem_sdiff.mp q.1.property).2, (Finset.mem_sdiff.mp q.2.1.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_freeSites (a₀ a₁ : Finset A) (b₀ b₁ : Finset B)
    (ha : Disjoint a₀ a₁) (hb : Disjoint b₀ b₁) {rA rB : ℕ}
    (ha₀ : a₀.card = rA) (ha₁ : a₁.card = rA)
    (hb₀ : b₀.card = rB) (hb₁ : b₁.card = rB) :
    Nat.card {p : Face A B G // p ∉ xSites a₀ a₁ b₀ b₁ ∪ zSites a₀ a₁ b₀ b₁} =
      (Fintype.card A - 2 * rA) * (Fintype.card B - 2 * rB) * Fintype.card G := by
  rw [Nat.card_congr (freeSiteEquiv a₀ a₁ b₀ b₁ ha hb), Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_union_of_disjoint ha, Finset.card_union_of_disjoint hb,
    ha₀, ha₁, hb₀, hb₁, two_mul, mul_assoc]

end

end QLDPCEncoding
