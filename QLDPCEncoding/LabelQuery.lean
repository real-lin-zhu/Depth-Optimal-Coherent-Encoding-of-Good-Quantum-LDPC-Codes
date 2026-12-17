import QLDPCEncoding.LabelLookup

namespace QLDPCEncoding.AdditiveFFT
open BitListing

/-- The endpoint depends on just one ordinal in a support enumeration. -/
structure LabelQuery {K X : Type} [DecidableEq K] (o : VisitOrder K) (x : WireOrder X) where
  name : X → K
  base : X → ℕ
  stride : X → ℕ
  correct : ∀ i, base i + stride i * (WireOrder.labels o).code (name i) = x.code i

namespace LabelQuery
variable {K X Y : Type} [DecidableEq K] (o : VisitOrder K)
    {x : WireOrder X} {y : WireOrder Y}

def empty : LabelQuery o WireOrder.empty :=
  ⟨Empty.elim,Empty.elim,Empty.elim,fun i => nomatch i⟩

def void (x : WireOrder X) : LabelQuery o (x.pairs WireOrder.empty) :=
  ⟨fun i => Empty.elim i.2,fun i => Empty.elim i.2,fun i => Empty.elim i.2,fun i => Empty.elim i.2⟩

def row (x : WireOrder X) : LabelQuery o (x.pairs (WireOrder.labels o)) where
  name := Prod.snd
  base i := o.items.length*x.code i.1
  stride _ := 1
  correct i := by rw [one_mul,add_comm]; rfl

omit [DecidableEq K] in
private theorem span (x : WireOrder X) (i : K) :
    (o.items.map (fun _ => x.tag.bound)).foldr max 0 = x.tag.bound := by
  have hm := WireTag.leMax (List.mem_map_of_mem (f := fun _ => x.tag.bound) (o.all i))
  apply Nat.le_antisymm _ hm
  induction o.items with
  | nil => exact Nat.zero_le _
  | cons j l ih => simp only [List.map_cons,List.foldr_cons]; exact max_le le_rfl ih

def block (x : WireOrder X) :
    LabelQuery o (WireOrder.family (T := fun _ => X) (WireOrder.labels o) (fun _ => x)) where
  name i := i.1
  base i := x.code i.2
  stride _ := x.tag.bound
  correct i := by
    change _ = x.code i.2 + (o.items.map (fun _ => x.tag.bound)).foldr max 0 *
      (WireOrder.labels o).code i.1
    rw [span o x i.1]

variable {o}
def append (u : LabelQuery o x) (v : LabelQuery o y) : LabelQuery o (x.append y) where
  name := Sum.elim u.name v.name
  base := Sum.elim u.base (fun i => x.tag.bound+v.base i)
  stride := Sum.elim u.stride v.stride
  correct i := by
    cases i with
    | inl i => exact u.correct i
    | inr i =>
      change x.tag.bound+v.base i+v.stride i*(WireOrder.labels o).code (v.name i) =
        x.tag.bound+y.code i
      rw [add_assoc,v.correct]

def records (u : LabelQuery o x) (key : K ↪ ℕ) (is : List X) :=
  is.map fun i => (key (u.name i),u.base i,u.stride i)

def finish (w : ℕ) (names : List ℕ) (rs : List (ℕ × ℕ × ℕ)) :
    Counted (Option (List ℕ)) :=
  let z := labelLookup w names (rs.map Prod.fst)
  let out := z.value.map fun ix => rs.zipWith (fun r j => r.2.1+r.2.2*j) ix
  ⟨out,z.work+rs.length*(10*(1+w)^2)⟩

theorem finish_spec (u : LabelQuery o x) (key : K ↪ ℕ) (is : List X) (w : ℕ) :
    let z := finish w (o.items.map key) (u.records key is)
    z.value = some (is.map x.code) ∧
    z.work ≤ labelBudget w o.items.length is.length + is.length*(10*(1+w)^2) := by
  have he : (u.records key is).map Prod.fst = (is.map u.name).map key := by
    simp [records,List.map_map,Function.comp_def]
  obtain ⟨hv,hw⟩ := labelLookup_spec o key w (is.map u.name)
  rw [List.length_map] at hw
  simp only [finish,he,hv,Option.map_some]
  constructor
  · congr 1
    unfold records
    clear he hv hw
    induction is with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.zipWith_cons_cons,u.correct]
      exact congrArg (List.cons _) ih
  · simp only [records,List.length_map] at *
    exact Nat.add_le_add_right hw _

end LabelQuery
end QLDPCEncoding.AdditiveFFT
