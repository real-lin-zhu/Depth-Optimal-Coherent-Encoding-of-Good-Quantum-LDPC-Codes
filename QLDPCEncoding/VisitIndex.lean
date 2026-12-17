import QLDPCEncoding.LabelArithmetic

namespace QLDPCEncoding.AdditiveFFT

/-- A rank function for an existing visit order. It must preserve the
order exactly, including distinct children of identical size. -/
structure VisitIndex {K : Type} (o : VisitOrder K) where
  rank : K → ℕ
  exactOrder : Ordinals o o.items.length rank

namespace VisitIndex
variable {K : Type} {o : VisitOrder K} {V : K → Type} {p : ∀ i, VisitOrder (V i)}

def localIndex [DecidableEq K] (o : VisitOrder K) : VisitIndex o :=
  ⟨(WireOrder.labels o).code,(WireOrder.labels o).scan_keys.symm⟩

def masks {I : Type} [DecidableEq I] {m : ℕ} (v : Fin m ≃ I) :
    VisitIndex (WireOrder.masks v).toVisitOrder :=
  ⟨maskNumber v,by rw [(Ordinals.masks v).length]; exact Ordinals.masks v⟩

theorem eq_position [DecidableEq K] (r : VisitIndex o) (i : K) :
    r.rank i = o.items.idxOf i := (r.exactOrder.code i).symm

abbrev Row (p : ∀ i, VisitOrder (V i)) := Σ i, ℕ × VisitIndex (p i)

/-- Child index and prefix length are stored together. -/
def directory (b : ∀ i, VisitIndex (p i)) : List K → ℕ → List (Row p)
  | [], _ => []
  | i::is, start => ⟨i,start,b i⟩ :: directory b is (start+(p i).items.length)

theorem directory_length (b : ∀ i, VisitIndex (p i)) (is : List K) (start : ℕ) :
    (directory b is start).length = is.length := by
  induction is generalizing start <;> simp_all [directory]

variable [DecidableEq K]

def resolve (f : K → Option (Row p)) (x : Σ i, V i) :=
  match f x.1 with
  | none => 0
  | some ⟨i,t,b⟩ => if h : x.1 = i then t + b.rank (h ▸ x.2) else 0

theorem resolve_eq (b : ∀ i, VisitIndex (p i)) (is : List K) (hn : is.Nodup)
    (start : ℕ) (f : K → Option (Row p))
    (hf : ∀ i ∈ is, f i = (directory b is start)[is.idxOf i]?) :
    (is.flatMap fun i => (p i).items.map fun j => resolve f ⟨i,j⟩) =
      List.range' start (is.flatMap fun i => (p i).items.map (Sigma.mk i)).length := by
  induction is generalizing start with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    have hx : f i = some ⟨i,start,b i⟩ := by
      rw [hf i (by simp)]
      simp [directory]
    have hy (k : K) (hk : k ∈ is) :
        f k = (directory b is (start+(p i).items.length))[is.idxOf k]? := by
      have hne : i ≠ k := by rintro rfl; contradiction
      rw [hf k (by simp [hk]),directory]
      simp [hne]
    have hr : (p i).items.map (fun j => resolve f ⟨i,j⟩) =
        List.range' start (p i).items.length := by
      have h : (p i).items.map (b i).rank = List.range (p i).items.length := (b i).exactOrder
      simp [resolve,hx]
      change (p i).items.map ((start + ·) ∘ (b i).rank) = _
      rw [← List.map_map, h]
      simp [List.range_eq_range',List.map_add_range']
    rw [List.flatMap_cons,hr,ih hs _ hy,List.flatMap_cons,List.length_append,List.length_map]
    simp

def join (a : VisitIndex o) (b : ∀ i, VisitIndex (p i)) : VisitIndex (o.join p) :=
  let rows := (directory b o.items 0).toArray
  let f := fun i => rows[a.rank i]?
  ⟨resolve f,by
    unfold Ordinals
    rw [VisitOrder.join_map,resolve_eq b o.items o.unique 0 f]
    · exact (List.range_eq_range').symm
    · intro i _
      simp [f,rows,eq_position]⟩

def labelTag (a : VisitIndex o) : WireTag K :=
  let g : K → Fin o.items.length := fun i =>
    ⟨a.rank i,by rw [eq_position]; exact List.idxOf_lt_length_iff.mpr (o.all i)⟩
  ⟨o.items.length,⟨g,by
    intro i j h
    apply (WireOrder.labels o).code.injective
    exact (a.exactOrder.code i).trans ((congrArg Fin.val h).trans (a.exactOrder.code j).symm)⟩⟩

theorem labelTag_eq (a : VisitIndex o) : a.labelTag = (WireOrder.labels o).tag := by
  apply congrArg (WireTag.mk o.items.length)
  ext i
  exact a.eq_position i

def labels (a : VisitIndex o) : WireOrder K :=
  ⟨o,inferInstance,a.labelTag,(WireOrder.labels o).scan,by
    rw [labelTag_eq];exact (WireOrder.labels o).correct⟩

theorem labels_eq (a : VisitIndex o) : a.labels = WireOrder.labels o := by
  unfold labels
  exact (show ∀ (t : WireTag K) (h : t = (WireOrder.labels o).tag),
    (⟨o,inferInstance,t,(WireOrder.labels o).scan,by rw [h]; exact (WireOrder.labels o).correct⟩ :
      WireOrder K) = WireOrder.labels o from by rintro _ rfl; rfl) _ a.labelTag_eq

end VisitIndex
end QLDPCEncoding.AdditiveFFT
