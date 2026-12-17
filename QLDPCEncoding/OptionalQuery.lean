import QLDPCEncoding.LabelQuery

namespace QLDPCEncoding.AdditiveFFT.LabelQuery
variable {K X Y : Type} [DecidableEq K] (o : VisitOrder K)

/-- A final dummy record handles wires with no support index.
Adding it last leaves the ordinal of every support element unchanged. -/
def padded : VisitOrder (Option K) where
  items := (o.items.map some) ++ [none]
  unique := List.nodup_append.mpr ⟨o.unique.map (fun _ _ => Option.some.inj),by simp,by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    simp at hy
    simp [hy]⟩
  all := by rintro (_|a) <;> simp [o.all]

theorem padded_code (k : K) :
    (WireOrder.labels (padded o)).code (some k) = (WireOrder.labels o).code k := by
  let f := fun t : Option K => t.elim o.items.length (WireOrder.labels o).code
  have h : Ordinals (padded o) (o.items.length+1) f := by
    have he : o.items.map (WireOrder.labels o).code = List.range o.items.length :=
      (WireOrder.labels o).scan_keys.symm
    unfold Ordinals
    simp only [padded,List.map_append,List.map_map,List.map_cons,List.map_nil,
      Function.comp_def,f,Option.elim,he,List.range_succ]
  exact h.code (some k)

def paddedKey (key : K ↪ ℕ) : Option K ↪ ℕ :=
  ⟨fun t => t.elim 0 (fun i => key i + 1),by
    rintro (_|i) (_|j) h <;> simp [Option.elim] at h ⊢
    exact h⟩

def direct (x : WireOrder X) : LabelQuery (padded o) x where
  name _ := none
  base := x.code
  stride _ := 0
  correct _ := by simp

variable {o} {x : WireOrder X} {y : WireOrder Y}

def pad (u : LabelQuery o x) : LabelQuery (padded o) x where
  name i := some (u.name i)
  base := u.base
  stride := u.stride
  correct i := by rw [padded_code,u.correct]

def duplicate (x : WireOrder X) (u : LabelQuery o y) : LabelQuery o (x.pairs y) where
  name i := u.name i.2
  base i := y.tag.bound*x.code i.1 + u.base i.2
  stride i := u.stride i.2
  correct i := by rw [add_assoc,u.correct,add_comm]; rfl

def ordinal (o : VisitOrder K) : LabelQuery o (WireOrder.labels o) where
  name := id
  base _ := 0
  stride _ := 1
  correct _ := by simp

omit [DecidableEq K] in
theorem padded_keys (key : K ↪ ℕ) :
    (padded o).items.map (paddedKey key) = (o.items.map key).map Nat.succ ++ [0] := by
  simp only [padded,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

end QLDPCEncoding.AdditiveFFT.LabelQuery
