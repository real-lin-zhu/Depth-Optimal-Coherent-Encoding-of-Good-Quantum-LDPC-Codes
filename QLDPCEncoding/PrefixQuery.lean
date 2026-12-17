import QLDPCEncoding.PrefixStore

namespace QLDPCEncoding.AdditiveFFT.VisitIndex
open TailEvaluation BinaryAddress
variable {K : Type} [DecidableEq K] {o : VisitOrder K} {V : K → Type}
    {p : ∀ i, VisitOrder (V i)} (a : VisitIndex o) (b : ∀ i, VisitIndex (p i))

theorem directory_hit (is : List K) (start : ℕ) (i : K) (hi : i ∈ is) :
    ∃ t, (directory b is start)[is.idxOf i]? = some ⟨i,t,b i⟩ := by
  induction is generalizing start with
  | nil => simp at hi
  | cons j js ih =>
    by_cases he : i = j
    · subst j; exact ⟨start,by simp [directory]⟩
    obtain ⟨t,ht⟩ := ih (start+(p j).items.length) (by simpa [he] using hi)
    exact ⟨t,by simp [directory,Ne.symm he,ht]⟩

def prefixQuery (ts : List BitStore) (key child : List Bool) : Counted (List Bool) := do
  let x ← readColumns key ts
  plus x child false

theorem prefixQuery_spec (w : ℕ) (hw : 1 ≤ w) (ho : o.items.length ≤ 2^w)
    (i : K) (y : V i) :
    let rows := offsets p w o.items (digits w 0)
    let ts := storeColumns w w rows.value
    let z := prefixQuery ts.value (digits w (a.rank i)) (digits w ((b i).rank y))
    z.value = digits w ((a.join b).rank ⟨i,y⟩) ∧
    z.work = 2+w*(w+11) ∧ ts.work = 1+w*(o.items.length*(4*w+7)+3) := by
  obtain ⟨t,ht⟩ := directory_hit b o.items 0 i (o.all i)
  rw [← a.eq_position i] at ht
  have hr : (a.join b).rank ⟨i,y⟩ = t+(b i).rank y := by
    simp [join,resolve,ht]
  let rows := (directory b o.items 0).map (fun x => digits w x.2.1)
  have hl : rows.length = o.items.length := by simp [rows,directory_length]
  have hi : a.rank i < rows.length := by
    rw [hl,a.eq_position]
    exact List.idxOf_lt_length_iff.mpr (o.all i)
  have hx : rows[a.rank i] = digits w t := by
    have h : rows[a.rank i]? = some (digits w t) := by simp [rows,ht]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  obtain ⟨he,hc⟩ := readColumns_spec w w rows (hl.le.trans ho) _ hi (by rw [hx,digitLength])
  rw [hx] at he
  obtain ⟨ha,hb⟩ := plus_spec w t ((b i).rank y) false
  have heq : (offsets p w o.items (digits w 0)).value = rows := (offsets_spec b _ _ _ hw).1
  simp only [prefixQuery,Counted.bind_work,Counted.bind_value,heq,he,hc,hr,ha,hb,
    storeColumns_work,hl,Bool.toNat_false,Nat.add_zero]
  exact ⟨trivial,by ring,trivial⟩

end QLDPCEncoding.AdditiveFFT.VisitIndex
