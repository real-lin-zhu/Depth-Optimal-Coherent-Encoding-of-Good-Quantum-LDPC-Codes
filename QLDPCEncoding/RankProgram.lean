import QLDPCEncoding.PrefixQuery

namespace QLDPCEncoding.AdditiveFFT.VisitIndex
open TailEvaluation BinaryAddress

/-- Local labels carry their visit ordinal. Each fork references a stored
prefix directory, with the parent path on the left and the child on the right. -/
inductive RankProgram where
  | label (bits : List Bool)
  | fork (ts : List BitStore) (parent child : RankProgram)

def RankProgram.run : RankProgram → Counted (List Bool)
  | .label bs => ⟨bs,bs.length+1⟩
  | .fork ts x y => do
    let a ← x.run
    let b ← y.run
    prefixQuery ts a b

def queryRate (w : ℕ) := 2+w*(w+11)
variable {K : Type} {o : VisitOrder K} {V : K → Type} {p : ∀ i, VisitOrder (V i)}

structure Reader (u : VisitIndex o) (limit w : ℕ) where
  path : K → RankProgram
  spec : ∀ i, (path i).run.value = digits w (u.rank i) ∧
    (path i).run.work ≤ limit*queryRate w

namespace Reader
variable {limit extra w : ℕ} {u : VisitIndex o}

def increase (a : Reader u limit w) (h : limit ≤ extra) : Reader u extra w :=
  ⟨a.path,fun i => ⟨(a.spec i).1,(a.spec i).2.trans (Nat.mul_le_mul_right _ h)⟩⟩

def relabel [DecidableEq K] (a : Reader u limit w) (v : VisitIndex o) : Reader v limit w :=
  ⟨a.path,fun i => ⟨by rw [(a.spec i).1,u.eq_position,v.eq_position],(a.spec i).2⟩⟩

def localLabels [DecidableEq K] (o : VisitOrder K) (w : ℕ) :
    Reader (localIndex o) o.items.length w :=
  ⟨fun i => .label (digits w (o.items.idxOf i)),fun i => by
    have hi := List.idxOf_lt_length_iff.mpr (o.all i)
    simp only [RankProgram.run,digitLength,eq_position]
    refine ⟨trivial,le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))⟩
    unfold queryRate
    nlinarith⟩

theorem localLabels_spec [DecidableEq K] (o : VisitOrder K) (w : ℕ) :
    o.items.map (localLabels o w).path =
      (labelRows w o.items.length).value.map RankProgram.label := by
  rw [labelRows_spec (localIndex o),List.map_map]
  simp [localLabels,eq_position,Function.comp_def]

def joined [DecidableEq K] (a : Reader u limit w) {b : ∀ i, VisitIndex (p i)}
    (c : ∀ i, Reader (b i) extra w) (hw : 1 ≤ w) (ho : o.items.length ≤ 2^w) :
    Reader (u.join b) (limit+extra+3) w :=
  let ts := (storeColumns w w (offsets p w o.items (digits w 0)).value).value
  ⟨fun y => .fork ts (a.path y.1) ((c y.1).path y.2),by
    rintro ⟨i,y⟩
    obtain ⟨ha,hx⟩ := a.spec i
    obtain ⟨hb,hy⟩ := (c i).spec y
    obtain ⟨he,hc,_⟩ := prefixQuery_spec u b w hw ho i y
    change (prefixQuery ts _ _).work = queryRate w at hc
    change (prefixQuery ts _ _).value = _ at he
    simp only [RankProgram.run,Counted.bind_value,Counted.bind_work,ha,hb,hc,he,add_mul]
    exact ⟨trivial,by omega⟩⟩

end Reader
end QLDPCEncoding.AdditiveFFT.VisitIndex
