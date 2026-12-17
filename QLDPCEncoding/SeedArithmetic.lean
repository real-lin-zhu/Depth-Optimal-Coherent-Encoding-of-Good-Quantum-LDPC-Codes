import QLDPCEncoding.FreeSeed
import QLDPCEncoding.Counted

namespace QLDPCEncoding.FreeSeed.Arithmetic

/-- A fixed order for the coefficients, including the constant word. -/
def words : ℕ → List Word
  | 0 => []
  | s+1 => 1 :: ((words s).map (FreeMonoid.of false * ·) ++
    (words s).map (FreeMonoid.of true * ·))

theorem length_words (s : ℕ) : (words s).length + 1 = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [words,List.length_cons,List.length_append,List.length_map,List.length_map,pow_succ]
    omega

theorem mem_words (s : ℕ) (w : Word) : w ∈ words s ↔ w.length < s := by
  induction s generalizing w with
  | zero => simp [words]
  | succ s ih =>
    rw [words,List.mem_cons,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (rfl | ⟨u,h,rfl⟩ | ⟨u,h,rfl⟩)
      · simp
      all_goals rw [FreeMonoid.length_mul,FreeMonoid.length_of]; have := (ih u).mp h; omega
    · obtain ⟨l,rfl⟩ := FreeMonoid.ofList.surjective w
      cases l with
      | nil => exact fun _ => Or.inl rfl
      | cons b l =>
        change (b :: l).length < s+1 → _
        intro h
        have hl : FreeMonoid.ofList l ∈ words s := (ih _).mpr (Nat.lt_of_succ_lt_succ h)
        cases b
        · exact Or.inr (Or.inl ⟨_,hl,rfl⟩)
        · exact Or.inr (Or.inr ⟨_,hl,rfl⟩)

theorem words_nodup (s : ℕ) : (words s).Nodup := by
  induction s with
  | zero => exact List.nodup_nil
  | succ s ih =>
    rw [words,List.nodup_cons,List.nodup_append]
    refine ⟨?_,ih.map (mul_right_injective _),ih.map (mul_right_injective _),?_⟩
    · simp only [List.mem_append,List.mem_map]
      rintro (⟨w,_,h⟩ | ⟨w,_,h⟩) <;> have := congrArg FreeMonoid.length h <;> simp at this
    · intro a ha b hb hab
      subst b
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,_,hu⟩ := List.mem_map.mp hb
      have hh := congrArg FreeMonoid.toList hu
      change true :: u.toList = false :: w.toList at hh
      simp at hh

abbrev Data := Index → Index → Word → Bit
def coefficients (M : Mat) : Data := fun i j w => (M i j).coeff w

def agrees (s : ℕ) (x y : Data) : Prop :=
  ∀ i j w, w ∈ words s → x i j w = y i j w

theorem equal_iff (s : ℕ) (M N : Mat) :
    proj s M = proj s N ↔ agrees s (coefficients M) (coefficients N) := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  constructor
  · intro h i j w hw
    have hz : ((M-N) i j).coeff w = 0 := not_ne_iff.mp fun hn =>
      ((mem_words s w).mp hw).not_ge (h i j w (Finsupp.mem_support_iff.mpr hn))
    simpa [coefficients,sub_eq_zero] using hz
  · intro h i j w hw
    by_contra! ht
    have he : (M i j).coeff w = (N i j).coeff w := h i j w ((mem_words s w).mpr ht)
    exact (Finsupp.mem_support_iff.mp hw) (by simp [he])

local instance wordEq : DecidableEq Word := fun x y =>
  decidable_of_iff (x.toList = y.toList) FreeMonoid.toList.injective.eq_iff

def pairs (s : ℕ) := (words s).product (words s)

def dot (s : ℕ) (x y : Word → Bit) (w : Word) : Counted Bit :=
  let terms := Counted.scan (pairs s) fun p =>
    (⟨if p.1*p.2 = w then x p.1 * y p.2 else 0,2*s+5⟩ : Counted Bit)
  ⟨terms.value.sum,terms.work⟩

theorem dot_value {s : ℕ} {x y : Word → Bit} {a b : Poly}
    (hx : ∀ w ∈ words s, x w = a.coeff w) (hy : ∀ w ∈ words s, y w = b.coeff w)
    (w : Word) (hw : w ∈ words s) : (dot s x y w).value = (a*b).coeff w := by
  let f := fun p : Word × Word => p.1*p.2 = w
  let _ : DecidablePred f := fun p => wordEq (p.1*p.2) w
  have hd : (pairs s).Nodup := (words_nodup s).product (words_nodup s)
  have hp : ∀ {p : Word × Word}, p ∈ (pairs s).toFinset.filter f ↔ p.1*p.2 = w := by
    rintro ⟨u,v⟩
    simp only [Finset.mem_filter,List.mem_toFinset,pairs,f]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    have ht := (mem_words s w).mp hw
    rw [← h,FreeMonoid.length_mul] at ht
    apply List.mem_product.mpr
    simp only [mem_words]
    omega
  rw [MonoidAlgebra.coeff_mul_antidiag a b w _ hp,Finset.sum_filter]
  simp only [dot,Counted.scan_value,← List.sum_toFinset _ hd]
  apply Finset.sum_congr rfl
  intro p h
  obtain ⟨ha,hb⟩ := List.mem_product.mp (List.mem_toFinset.mp h)
  rw [hx _ ha,hy _ hb]

theorem dot_work (s : ℕ) (x y : Word → Bit) (w : Word) :
    (dot s x y w).work = (words s).length^2*(2*s+5) := by
  simp [dot,Counted.scan_work,pairs,pow_two,List.map_const']
  exact List.length_product _ _

def entry (s : ℕ) (x y : Data) (i j : Index) (w : Word) : Counted Bit :=
  let a := Counted.scan (List.finRange 3) fun k => dot s (x i k) (y k j) w
  ⟨a.value.sum,a.work+3⟩

theorem entry_value {s : ℕ} {x y : Data} {M N : Mat}
    (hx : agrees s x (coefficients M)) (hy : agrees s y (coefficients N))
    (i j : Index) (w : Word) (hw : w ∈ words s) :
    (entry s x y i j w).value = coefficients (M*N) i j w := by
  simp only [entry,Counted.scan_value,coefficients,Matrix.mul_apply,MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro k _
  exact dot_value (hx i k) (hy k j) w hw

theorem entry_work (s : ℕ) (x y : Data) (i j : Index) (w : Word) :
    (entry s x y i j w).work = 3*((words s).length^2*(2*s+5))+3 := by
  simp [entry,Counted.scan_work,dot_work,List.map_const']
  ring

abbrev Address := Index × Index × Word

def addresses (s : ℕ) : List Address :=
  (List.finRange 3).product ((List.finRange 3).product (words s))

def multiply (s : ℕ) (x y : Data) : Counted (List Bit) :=
  Counted.scan (addresses s) fun p => entry s x y p.1 p.2.1 p.2.2

def pack (s : ℕ) (x : Data) : List Bit :=
  (addresses s).map fun p => x p.1 p.2.1 p.2.2

theorem multiply_value {s : ℕ} {x y : Data} {M N : Mat}
    (hx : agrees s x (coefficients M)) (hy : agrees s y (coefficients N)) :
    (multiply s x y).value = pack s (coefficients (M*N)) := by
  rw [multiply,Counted.scan_value,pack]
  apply List.map_congr_left
  rintro ⟨i,j,w⟩ hw
  exact entry_value hx hy i j w (List.mem_product.mp (List.mem_product.mp hw).2).2

theorem pack_equal (s : ℕ) (M N : Mat) :
    pack s (coefficients M) = pack s (coefficients N) ↔ proj s M = proj s N := by
  rw [equal_iff,pack,pack,List.map_inj_left]
  constructor
  · intro h i j w hw
    exact h (i,j,w) (List.mem_product.mpr ⟨by simp,List.mem_product.mpr ⟨by simp,hw⟩⟩)
  · rintro h ⟨i,j,w⟩ hw
    exact h i j w (List.mem_product.mp (List.mem_product.mp hw).2).2

theorem multiply_work (s : ℕ) (x y : Data) :
    (multiply s x y).work = 3*(3*(words s).length)*(3*((words s).length^2*(2*s+5))+3) := by
  simp [multiply,Counted.scan_work,entry_work,List.map_const',addresses]
  change (List.finRange 3 ×ˢ (List.finRange 3 ×ˢ words s)).length = _
  rw [List.length_product,List.length_product,List.length_finRange]

def fetch (p : Address) : List Address → List Bit → Bit
  | q :: qs, a :: more => if p = q then a else fetch p qs more
  | _, _ => 0

theorem fetch_map {p : Address} (f : Address → Bit) (l : List Address) (h : p ∈ l) :
    fetch p l (l.map f) = f p := by
  induction l with
  | nil => contradiction
  | cons q qs ih =>
    rw [List.map_cons,fetch]
    split
    · rename_i he; rw [he]
    · rename_i hn; exact ih ((List.mem_cons.mp h).resolve_left hn)

def unpack (s : ℕ) (v : List Bit) : Data :=
  fun i j w => fetch (i,j,w) (addresses s) v

theorem unpack_pack (s : ℕ) (x : Data) : agrees s (unpack s (pack s x)) x := by
  intro i j w hw
  exact fetch_map (p := (i,j,w)) (fun p => x p.1 p.2.1 p.2.2) (addresses s)
    (List.mem_product.mpr ⟨by simp,List.mem_product.mpr ⟨by simp,hw⟩⟩)

/-- A product on finite binary records, using no quotient representative
or auxiliary table as input. -/
def packedProduct (s : ℕ) (x y : List Bit) : List Bit :=
  (multiply s (unpack s x) (unpack s y)).value

theorem product_correct (s : ℕ) (M N : Mat) :
    packedProduct s (pack s (coefficients M)) (pack s (coefficients N)) =
      pack s (coefficients (M*N)) :=
  multiply_value (unpack_pack _ _) (unpack_pack _ _)

theorem length_pack (s : ℕ) (x : Data) : (pack s x).length = 9*(words s).length := by
  rw [pack,List.length_map]
  change (List.finRange 3 ×ˢ (List.finRange 3 ×ˢ words s)).length = _
  rw [List.length_product,List.length_product,List.length_finRange,← Nat.mul_assoc]

theorem work_bound (s : ℕ) (hs : 1 ≤ s) (x y : Data) :
    let h := Nat.log 2 (Fintype.card (seed s))+2
    (multiply s x y).work ≤ 3*(3*h)*(3*(h^2*(2*h+5))+3) := by
  intro h
  have hw : (words s).length ≤ h := by
    unfold h
    have := length_words s
    have := size s hs
    omega
  have hpow : s < 2^s := Nat.lt_two_pow_self
  have hsh : s ≤ h := by have := length_words s; omega
  rw [multiply_work]
  gcongr

end QLDPCEncoding.FreeSeed.Arithmetic
