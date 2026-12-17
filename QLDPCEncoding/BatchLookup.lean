import QLDPCEncoding.ReservationLookup
import QLDPCEncoding.TableStep

namespace QLDPCEncoding.PrefixAllocation
variable {K I J M : Type} [DecidableEq K] {W : K → Type} {n m : ℕ}

def withBoundary (sizes : K → ℕ) (m : ℕ) : Option K → ℕ
  | none => m
  | some k => sizes k

def withKeys (key : K ↪ ℕ) : Option K ↪ ℕ where
  toFun := fun x => Option.elim x 0 (fun k => key k + 1)
  inj' := by
    rintro (_|a) (_|b) h <;> simp [key.injective.eq_iff] at h ⊢
    exact h

def name (key : K ↪ ℕ) (sizes : K → ℕ) (ord : ∀ k, W k ≃ Fin (sizes k))
    (e : I ⊕ J ↪ M) (num : M → Fin m) :
    AdditionWires I J (Σ k, W k) → ℕ × ℕ
  | .inl i => (0,(num (e (.inl i))).val)
  | .inr (.inl j) => (0,(num (e (.inr j))).val)
  | .inr (.inr p) => (key p.1+1,(ord p.1 p.2).val)

def addr (num : M → Fin m) : M ⊕ Fin n → ℕ :=
  Sum.elim (fun i => (num i).val) (fun j => m+j.val)

theorem names_spec (w : ℕ) (sizes : K → ℕ) (key : K ↪ ℕ)
    (ord : ∀ k, W k ≃ Fin (sizes k)) (roots : List K)
    (hn : roots.Nodup) (ha : ∀ i, i ∈ roots) (h : total sizes roots ≤ n)
    (e : I ⊕ J ↪ M) (num : M → Fin m)
    (xs : List (AdditionWires I J (Σ k, W k))) :
    let z := locate w (withBoundary sizes m) (withKeys key) (none :: roots.map some)
      (xs.map (name key sizes ord e num))
    z.value = some (xs.map fun x => addr num (TableStep.layout e (reserve sizes ord roots ha h) x)) ∧
    z.work ≤ locateBudget w (roots.length+1) xs.length := by
  let R := none :: roots.map some
  let s := withBoundary sizes m
  let V : Option K → Type := fun k => Option.elim k (Fin m) W
  let o : ∀ k, V k ≃ Fin (s k) := fun k => by
    cases k with
    | none => exact Equiv.refl _
    | some k => exact ord k
  let p : AdditionWires I J (Σ k, W k) → Σ k, V k
    | .inl i => ⟨none,num (e (.inl i))⟩
    | .inr (.inl j) => ⟨none,num (e (.inr j))⟩
    | .inr (.inr a) => ⟨some a.1,a.2⟩
  have hd : R.Nodup := List.nodup_cons.mpr ⟨by simp,hn.map (fun _ _ => Option.some.inj)⟩
  have hall : ∀ i, i ∈ R := by rintro (_|i) <;> simp [R,ha]
  have ht : total s R ≤ m+n := by
    simpa [total,R,List.map_map,Function.comp_def,s,withBoundary] using Nat.add_le_add_left h m
  have off (i : K) : offset s (some i) (roots.map some) = offset sizes i roots := by
    clear hd hall ht hn ha h R
    induction roots with
    | nil => rfl
    | cons a as ih => simp [offset,ih,s,withBoundary]
  have he : (xs.map p).map (fun a => (withKeys key a.1,(o a.1 a.2).val)) =
      xs.map (name key sizes ord e num) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro (i|j|a) _ <;> rfl
  obtain ⟨a,b⟩ := locate_spec w s (withKeys key) o R hd hall ht (xs.map p)
  rw [he] at a b
  rw [List.length_map,show R.length = roots.length+1 by simp [R]] at b
  refine ⟨a.trans (congrArg some ?_),b⟩
  rw [List.map_map]
  apply List.map_congr_left
  rintro (i|j|v) _
  · exact Nat.zero_add _
  · exact Nat.zero_add _
  · change m + offset s (some v.1) (roots.map some) + (ord v.1 v.2).val =
      m + (offset sizes v.1 roots + (ord v.1 v.2).val)
    rw [off,add_assoc]

end QLDPCEncoding.PrefixAllocation
