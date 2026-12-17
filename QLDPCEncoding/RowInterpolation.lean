import QLDPCEncoding.MaskedSection
import QLDPCEncoding.FieldCircuit

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
variable {K I B U R : Type}

theorem rankBound (l : List K) (p : Path l) : rank l p < 2^l.length := by
  induction l with
  | nil => simp [rank]
  | cons b l ih =>
    obtain ⟨t,p⟩ := p
    specialize ih p
    cases t <;> simp only [rank, List.length_cons, pow_succ, Bool.false_eq_true, if_false, if_true] <;> omega

theorem rankInjective (l : List K) : Function.Injective (rank l) := by
  induction l with
  | nil => rintro ⟨⟩ ⟨⟩ _; rfl
  | cons b l ih =>
    rintro ⟨t,p⟩ ⟨u,q⟩ he
    have hp := rankBound l p
    have hq := rankBound l q
    cases t <;> cases u <;> simp only [rank,Bool.false_eq_true,if_false,if_true] at he
    · rw [ih (by omega : rank l p = rank l q)]
    · omega
    · omega
    · rw [ih (by omega : rank l p = rank l q)]

abbrev Slot (B : Type) (l : List K) (r : ℕ) (I : Type) :=
  B × {p : Path l // rank l p < r} × I

def fill (l : List K) (r : ℕ) : Bits (Slot B l r I) →ₗ[Bit] Bits (ArrayWire B l I) where
  toFun x p := if h : rank l p.2.1 < r then x (p.1,⟨p.2.1,h⟩,p.2.2) else 0
  map_add' x y := by funext p; by_cases h : rank l p.2.1 < r <;> simp [h]
  map_smul' a x := by funext p; by_cases h : rank l p.2.1 < r <;> simp [h]

variable [Fintype I] [Fintype B]

theorem slotBound (l : List K) (r : ℕ) :
    Fintype.card (Slot B l r I) ≤ Fintype.card B * (r * Fintype.card I) := by
  let f : {p : Path l // rank l p < r} → Fin r := fun p => ⟨_,p.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (rankInjective l (congrArg Fin.val h))
  rw [Fintype.card_prod,Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by
    simpa using Fintype.card_le_of_injective f hf))

variable [DecidableEq I] [DecidableEq B] [DecidableEq U]
  (row : R ↪ U × B × I)

def sample (l : List K) (point : U → Path l) : Bits (ArrayWire B l I) →ₗ[Bit] Bits R where
  toFun x i := x ((row i).2.1,point (row i).1,(row i).2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowMap (l : List K) (point : U → Path l) (L : List (List (CNOT (ArrayWire B l I))))
    (r : ℕ) : Bits (Slot B l r I) →ₗ[Bit] Bits R :=
  (sample row l point).comp ((CNOT.linearRun L.flatten).comp (fill l r))

variable [Field K] [CharP K 2] [Algebra Bit K] [Fintype K] [AddCommGroup I]
  (e : K ≃ₗ[Bit] Bits I)

include e in
theorem rowCircuit (hc : Fintype.card K = 2 ^ Fintype.card I)
    {l : List K} (p : Path l ≃ K) (point : U ↪ Path l)
    (L : List (List (CNOT (ArrayWire B l I)))) (program : IsFieldProgram e p L) :
      ∀ (r : ℕ) (S : Finset U), S.card ≤ r → ∀ x : Bits R,
        ∃ y, ∀ i, (row i).1 ∈ S → rowMap row l point L r y i = x i := by
  intro r S hs x
  let s := Fintype.card I
  let nodes := point.trans p.toEmbedding
  obtain ⟨_,_,_,_,run⟩ := program
  by_cases hz : S = ∅
  · exact ⟨0,fun i h => by simp [hz] at h⟩
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  have hcard : S.card ≤ 2^s := by
    rw [← hc]
    simpa using Fintype.card_le_of_injective (fun i : S => nodes i.val)
      (fun _ _ h => Subtype.ext (nodes.injective h))
  let z := Function.extend row x (fun _ => 0)
  let data := fun b u => e.symm (fun i => z (u,b,i))
  let P := fun b => Lagrange.interpolate S nodes (data b)
  have hdeg (b) : (P b).natDegree < S.card := by
    have h := Lagrange.degree_interpolate_lt (data b) (nodes.injective.injOn (s := S))
    by_cases hp : P b = 0
    · simpa [hp] using hpos
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr h
  obtain ⟨f,hf,hr,_⟩ := run P (fun b => lt_of_lt_of_le (hdeg b) hcard)
  let y : Bits (Slot B l r I) := fun t => e (f t.1 t.2.1.val) t.2.2
  have hy : fill l r y = encode e l f := by
    funext t
    change (if h : rank l t.2.1 < r then y (t.1,⟨t.2.1,h⟩,t.2.2) else 0) = e (f t.1 t.2.1) t.2.2
    split
    · rfl
    · rename_i h
      rw [hf _ _ (lt_of_lt_of_le (hdeg _) (hs.trans (le_of_not_gt h))),map_zero]
      rfl
  refine ⟨y,fun i hi => ?_⟩
  simp only [rowMap,LinearMap.comp_apply,hy,CNOT.linearRun_apply,hr]
  change e ((P (row i).2.1).eval (nodes (row i).1)) (row i).2.2 = _
  unfold P
  rw [Lagrange.eval_interpolate_at_node _ nodes.injective.injOn hi]
  unfold data
  rw [e.apply_symm_apply]
  exact row.injective.extend_apply x _ i

section Split
variable {T : Type} (assign : R → U) (C : Bits T →ₗ[Bit] Bits R)
    (r : ℕ) (hC : ∀ S : Finset U, S.card ≤ r → ∀ x : Bits R,
      ∃ y, ∀ i, assign i ∈ S → C y i = x i)

open BinaryKernelElimination

/-- Given the two finite orders, the shared coefficients are determined
by the same ordered elimination for every mask. -/
def sharedMap {m n : ℕ} (rows : Fin m ≃ R) (cols : Fin n ≃ T) (S : Finset U) :
    Bits R →ₗ[Bit] Bits T :=
  orderedSection rows cols C (fun j => decide (assign (rows j) ∈ S))

include hC in
theorem linearPreimage {m n : ℕ} (rows : Fin m ≃ R) (cols : Fin n ≃ T)
    (S : Finset U) (hs : S.card ≤ r) (x : Bits R) (i : R) (hi : assign i ∈ S) :
    C (sharedMap assign C rows cols S x) i = x i := by
  apply orderedSection_value
  · intro z
    obtain ⟨y,hy⟩ := hC S hs z
    exact ⟨y,fun j hj => hy j (by simpa using hj)⟩
  · simpa using hi

include hC in
theorem rowSplit {m n : ℕ} (rows : Fin m ≃ R) (cols : Fin n ≃ T) :
    ∃ A : Finset U → Bits R →ₗ[Bit] Bits T,
      (∀ S : Finset U, S.card ≤ r → A S = sharedMap assign C rows cols S) ∧
      ∀ f : Finset U → Bits R, (∀ S, r < S.card → f S = 0) →
      let shared := fun S => A S (f S)
      let residual := fun S => f S + C (shared S)
      (∀ S, r < S.card → shared S = 0 ∧ residual S = 0) ∧
      (∀ S i, assign i ∈ S → residual S i = 0) ∧
      ∀ (t : Finset U) i, (∑ S ∈ t.powerset, f S i) =
        C (∑ S ∈ t.powerset, shared S) i +
          ∑ S ∈ (t.erase (assign i)).powerset, residual S i := by
  classical
  let A := fun S : Finset U => if S.card ≤ r then
    sharedMap assign C rows cols S else 0
  refine ⟨A,fun S hs => if_pos hs,?_⟩
  intro f hf shared residual
  have hzero (S : Finset U) (h : r < S.card) : shared S = 0 ∧ residual S = 0 := by
    simp [shared,residual,hf S h]
  have omitRow (S : Finset U) (i : R) (hi : assign i ∈ S) : residual S i = 0 := by
    by_cases h : S.card ≤ r
    · change f S i + C (A S (f S)) i = 0
      unfold A
      rw [if_pos h,linearPreimage assign C r hC rows cols S h _ _ hi,binary_add_self]
    · rw [(hzero S (lt_of_not_ge h)).2]; rfl
  refine ⟨hzero,omitRow,fun t i => ?_⟩
  have he : (t.erase (assign i)).powerset =
      t.powerset.filter fun S => assign i ∉ S := by
    ext S
    simp only [Finset.mem_powerset,Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (Finset.erase_subset _ _),fun h' =>
      Finset.notMem_erase _ _ (h h')⟩, fun ⟨h,hn⟩ a ha =>
        Finset.mem_erase.mpr ⟨fun e => hn (e ▸ ha),h ha⟩⟩
  rw [he,Finset.sum_filter,map_sum,Finset.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  have h : f S i = C (shared S) i + residual S i := by
    change _ = _ + (f S i + C (shared S) i)
    rw [add_left_comm,binary_add_self,add_zero]
  by_cases hi : assign i ∈ S
  · rw [if_neg (not_not.mpr hi),← omitRow S i hi]; exact h
  · rw [if_pos hi]; exact h

end Split

include e in
/-- One grouped split of Appendix E.1. An injection into the padded row
array assigns each row to one variable, one symbol and one bit. The
shared rows are exactly the inputs of the physical transform below. -/
theorem groupedSplit [Fintype U] [Fintype R]
    (hc : Fintype.card K = 2 ^ Fintype.card I)
    (hu : Fintype.card U ≤ Fintype.card K)
    (hpad : Fintype.card R ≤ Fintype.card U * (Fintype.card B * Fintype.card I))
    (r : ℕ) :
    let s := Fintype.card I
    ∃ (row : R ↪ U × B × I) (l : List K) (point : U ↪ Path l)
      (L : List (List (CNOT (ArrayWire B l I)))),
      l.length = s ∧ CNOT.ValidLayers L ∧ L.length = s * (s+1) ∧
      L.flatten.length ≤ s * (s+1) * (Fintype.card B * 2^s * s) ∧
      Fintype.card (Slot B l r I) ≤ Fintype.card B * (r * s) ∧
      ∃ A : Finset U → Bits R →ₗ[Bit] Bits (Slot B l r I),
        ∀ f : Finset U → Bits R, (∀ S, r < S.card → f S = 0) →
        let shared := fun S => A S (f S)
        let residual := fun S => f S + rowMap row l point L r (shared S)
        (∀ S, r < S.card → shared S = 0 ∧ residual S = 0) ∧
        (∀ S i, (row i).1 ∈ S → residual S i = 0) ∧
        ∀ (t : Finset U) i,
          let input := fill l r (∑ S ∈ t.powerset, shared S)
          let output := CNOT.run L.flatten input
          (∑ S ∈ t.powerset, f S i) = sample row l point output i +
            (∑ S ∈ (t.erase (row i).1).powerset, residual S i) ∧
          CNOT.run L.flatten.reverse output = input := by
  intro s
  let row : R ↪ U × B × I := (Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_prod] using hpad)).some
  let nodes : U ↪ K := (Function.Embedding.nonempty_of_card_le hu).some
  obtain ⟨l,p,L,program⟩ :=
    fieldEvaluation (B := B) e hc _ (Finset.univ : Finset I).nodup_toList (by simp)
  let point := nodes.trans p.symm.toEmbedding
  have hC := rowCircuit row e hc p point L program
  obtain ⟨hl,hv,hd,hg,_⟩ := program
  obtain ⟨A,_,hA⟩ := rowSplit (fun i => (row i).1) (rowMap row l point L r) r (hC r)
    (Fintype.equivFin R).symm (Fintype.equivFin _).symm
  refine ⟨row,l,point,L,hl,hv,hd,hg,slotBound l r,A,?_⟩
  intro f hf shared residual
  obtain ⟨hz,ho,he⟩ := hA f hf
  refine ⟨hz,ho,?_⟩
  intro t i input output
  refine ⟨?_,CNOT.run_reverse_run _ _⟩
  have h := he t i
  simp only [rowMap,LinearMap.comp_apply,CNOT.linearRun_apply] at h
  simpa only [output,input,residual,shared,rowMap,LinearMap.comp_apply,CNOT.linearRun_apply] using h

end
end QLDPCEncoding.AdditiveFFT
