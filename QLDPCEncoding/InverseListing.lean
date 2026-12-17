import QLDPCEncoding.ListingPeriod
import QLDPCEncoding.TranslationTerms
import QLDPCEncoding.Counted

namespace QLDPCEncoding.InverseListing

variable {I G : Type} [Group G] [DecidableEq I] [DecidableEq G] {n r : ℕ}

/-- Scan a single sparse row. The charge counts each translation lookup,
including a possible group operation and XOR, as one address operation. -/
def cell (x : Line I G) (p : I × G) : List (TranslationTerm I I G) → Counted Bit
  | [] => ⟨0,1⟩
  | t :: ts =>
    let u := cell x p ts
    ⟨(if p.1 = t.destination then x (t.source,t.shift⁻¹*p.2) else 0) + u.value,1+u.work⟩

theorem cell_work (x : Line I G) (p : I × G) (ts : List (TranslationTerm I I G)) :
    (cell x p ts).work = ts.length+1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [cell,List.length_cons,ih]; omega

/-- The vector is materialized before the next step. -/
def tabulate (order : Fin n ≃ I × G) (f : I × G → Counted Bit) : Counted (Vector Bit n) :=
  let data := Vector.ofFn fun i => f (order i)
  ⟨data.map Counted.value,(data.toList.map Counted.work).sum⟩

theorem tabulate_work (order : Fin n ≃ I × G) (f : I × G → Counted Bit)
    (b : ℕ) (h : ∀ p, (f p).work = b) : (tabulate order f).work = n*b := by
  simp [tabulate,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,h,List.ofFn_const]

def read (order : Fin n ≃ I × G) (v : Vector Bit n) : Line I G :=
  fun p => v[order.symm p]

theorem read_tabulate (order : Fin n ≃ I × G) (f : I × G → Counted Bit) (p : I × G) :
    read order (tabulate order f).value p = (f p).value := by
  simp [read,tabulate]

def scan (order : Fin n ≃ I × G) (ts : List (TranslationTerm I I G)) (j : I) :
    ℕ → Counted (Vector Bit n)
  | 0 => tabulate order fun p => ⟨if p = (j,1) then 1 else 0,1⟩
  | k+1 => do
    let v ← scan order ts j k
    tabulate order fun p => cell (read order v) p ts

theorem scan_work (order : Fin n ≃ I × G) (ts : List (TranslationTerm I I G)) (j : I) (k : ℕ) :
    (scan order ts j k).work = n*(1+k*(ts.length+1)) := by
  induction k with
  | zero =>
    rw [scan,tabulate_work _ _ 1 (fun _ => rfl)]
    simp
  | succ k ih =>
    rw [scan,Counted.bind_work,ih,tabulate_work _ _ _ (fun p => cell_work _ p ts)]
    ring

variable [Fintype I] [Fintype G]

theorem cell_eq (x : Line I G) (p : I × G) (ts : List (TranslationTerm I I G)) :
    (cell x p ts).value = (translationLayers ts).linear x p := by
  rcases p with ⟨i,g⟩
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [cell,translationLayers,List.map_cons,SparseLayers.linear,
      LinearMap.add_apply,Pi.add_apply,TranslationTerm.matching_apply,ih]

theorem scan_eq (order : Fin n ≃ I × G) (ts : List (TranslationTerm I I G)) (j : I) (k : ℕ) :
    read order (scan order ts j k).value =
      regularLine ((ts.map TranslationTerm.matrix).sum^k)
        (lineOfCoefficients (Pi.single j 1)) := by
  induction k with
  | zero =>
    rw [pow_zero,regularLine_one]
    funext ⟨i,g⟩
    rw [scan,read_tabulate]
    by_cases hi : i = j
    · subst i
      simp
      change _ = (Finsupp.single (1:G) (1:Bit)) g
      simp [Finsupp.single_apply,eq_comm]
    · simp [hi]
  | succ k ih =>
    rw [pow_succ',regularLine_mul,LinearMap.comp_apply,← ih]
    funext p
    rw [scan,Counted.bind_value,read_tabulate,cell_eq,translationLayers_regularLine]

def columns (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (ts : List (TranslationTerm I I G)) (k : ℕ) : Counted (Vector (Vector Bit n) r) :=
  let data := Vector.ofFn fun i => scan order ts (rows i) k
  ⟨data.map Counted.value,(data.toList.map Counted.work).sum⟩

theorem columns_work (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (ts : List (TranslationTerm I I G)) (k : ℕ) :
    (columns order rows ts k).work = r*(n*(1+k*(ts.length+1))) := by
  simp [columns,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,scan_work,List.ofFn_const]

theorem inverseCoefficients [Nonempty I] (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (E : Subgroup G) (hG : IsPGroup 2 G) (hE : ∀ e : E, e^2 = 1)
    (U : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (hu : U.val.map (augmentation (E := G)) = 1)
    (ts : List (TranslationTerm I I G)) (ht : (ts.map TranslationTerm.matrix).sum = U.val) :
    let h := Nat.card (G ⧸ E)
    let k := 2^(Nat.log 2 (2*(r*h))+1)-1
    let a := columns order rows ts k
    a.work ≤ r*(n*(1+4*r*h*(ts.length+1))) ∧
    ∀ i j g, read order a.value[rows.symm j] (i,g) = ((U⁻¹).val i j).coeff g := by
  intro h k a
  have hr : Fintype.card I = r := (Fintype.card_congr rows.symm).trans (Fintype.card_fin _)
  have H := listingExponent E hG hE U hu
  rw [hr] at H
  have hk : k < 4*r*h ∧ U.val^k = (U⁻¹).val := H
  constructor
  · unfold a
    rw [columns_work]
    gcongr
    exact hk.1.le
  · intro i j g
    have hx : a.value[rows.symm j] = (scan order ts j k).value := by simp [a,columns]
    rw [hx,scan_eq,ht,hk.2]
    simp [regularLine,Matrix.mulVec_single]

end QLDPCEncoding.InverseListing
