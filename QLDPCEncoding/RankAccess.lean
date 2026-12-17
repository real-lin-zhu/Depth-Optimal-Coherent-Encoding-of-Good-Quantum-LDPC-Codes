import QLDPCEncoding.RankProgram
import QLDPCEncoding.ChildAccess
import QLDPCEncoding.IndexedForest

namespace QLDPCEncoding.AdditiveFFT.VisitIndex

variable {K : Type} {o : VisitOrder K} {V : K → Type} {p : ∀ i, VisitOrder (V i)}

/-- Counts comparisons and indexed prefix reads. -/
structure Access (u : VisitIndex o) (limit w : ℕ) where
  binary : Reader u limit w
  get : K → Counted ℕ
  spec : ∀ i, (get i).value = u.rank i ∧ (get i).work ≤ limit

namespace Access
variable {limit extra w : ℕ} {u : VisitIndex o}

def increase (a : Access u limit w) (h : limit ≤ extra) : Access u extra w :=
  ⟨a.binary.increase h,a.get,fun i => ⟨(a.spec i).1,(a.spec i).2.trans h⟩⟩

def find [DecidableEq K] (i : K) : List K → Counted ℕ
  | [] => ⟨0,0⟩
  | j::js =>
    if i = j then ⟨0,1⟩ else
      let r := find i js
      ⟨r.value+1,r.work+1⟩

theorem find_spec [DecidableEq K] (i : K) (xs : List K) :
    (find i xs).value = xs.idxOf i ∧ (find i xs).work ≤ xs.length := by
  induction xs with
  | nil => simp [find]
  | cons j js ih =>
    by_cases h : i = j
    · subst j; simp [find]
    · simp [find,h,Ne.symm h,ih.1,ih.2]

def linear [DecidableEq K] (o : VisitOrder K) (w : ℕ) : Access (localIndex o) o.items.length w :=
  ⟨Reader.localLabels o w,fun i => find i o.items,fun i => by rw [eq_position]; exact find_spec i _⟩

def joined [DecidableEq K] (a : Access u limit w) {b : ∀ i, VisitIndex (p i)}
    (c : ∀ i, Access (b i) extra w) (hw : 1 ≤ w) (ho : o.items.length ≤ 2^w) :
    Access (u.join b) (limit+extra+3) w :=
  let xs := (directory b o.items 0).toArray
  let f := fun y : Σ i, V i => do
    let j ← a.get y.1
    let z ← (c y.1).get y.2
    match xs[j]? with
    | none => pure 0
    | some r => (⟨if y.1 = r.1 then r.2.1+z else 0,3⟩ : Counted ℕ)
  ⟨a.binary.joined (fun i => (c i).binary) hw ho,f,by
    rintro ⟨i,y⟩
    obtain ⟨ha,hw⟩ := a.spec i
    obtain ⟨hc,ht⟩ := (c i).spec y
    simp only [f,Counted.bind_work,Counted.bind_value,ha,hc,VisitIndex.join,resolve]
    cases e : xs[u.rank i]? with
    | none =>
      exact ⟨rfl,by dsimp only [Counted.pure_work]; omega⟩
    | some r =>
      obtain ⟨j,t,d⟩ := r
      have hmem : (⟨j,t,d⟩ : Row p) ∈ directory b o.items 0 := by
        simpa only [xs,Array.mem_toArray] using Array.mem_of_getElem? e
      have agree (is : List K) (start : ℕ) (h : (⟨j,t,d⟩ : Row p) ∈ directory b is start) :
          d = b j := by
        induction is generalizing start with
        | nil => simp [directory] at h
        | cons k ks ih =>
          rw [directory,List.mem_cons] at h
          rcases h with h|h
          · cases h; rfl
          · exact ih _ h
      have hd := agree _ _ hmem
      subst d
      by_cases hij : i = j
      · subst j; simp; omega
      · simp [hij]; omega⟩

end Access
end QLDPCEncoding.AdditiveFFT.VisitIndex
