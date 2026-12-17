import QLDPCEncoding.TailFields

namespace QLDPCEncoding.AdditiveFFT.LabelQuery.Fields
open BinaryAddress TailEvaluation
variable {K X : Type} [DecidableEq K] {o : VisitOrder K} {x : WireOrder X}
    {u : LabelQuery o x} {m : ℕ} (a : Fields u (110+20*m))

def rows (w : ℕ) : List X → List ℕ → Counted (List (List Bool))
  | i::is,j::js =>
    let r := a.run w i
    let b := BinaryAddress.combine w r.value.2 (digits w j) r.value.1
    let z := rows w is js
    ⟨b.value::z.value,r.work+b.work+w+z.work⟩
  | _,_ => pure []

theorem rows_spec (w : ℕ) (hx : x.tag.bound ≤ 2^w) (ho : o.items.length ≤ 2^w)
    (is : List X) :
    let t := a.rows w is ((is.map u.name).map (WireOrder.labels o).code)
    t.value = is.map (fun i => digits w (x.code i)) ∧
    t.work ≤ is.length*((120+20*m)*(1+w)^2) := by
  induction is with
  | nil => simp [rows]
  | cons i is ih =>
    have hj : (WireOrder.labels o).code (u.name i) < 2^w :=
      lt_of_lt_of_le ((WireOrder.labels o).tag.encode (u.name i)).isLt ho
    obtain ⟨ha,hb⟩ := affine_spec w (u.base i) (u.stride i) _ hj
    rw [u.correct] at ha
    dsimp only [affine] at ha hb
    obtain ⟨hr,hw⟩ := a.spec w hx i
    obtain ⟨hv,hc⟩ := ih
    simp only [List.map_cons,rows,hr,ha,hv,List.length_cons,Nat.succ_mul is.length]
    exact ⟨trivial,by rw [show 120+20*m = 110+20*m+10 by omega,add_mul (110+20*m)] at hc ⊢; omega⟩

def lookup (w : ℕ) (names : List ℕ) (key : K ↪ ℕ) (is : List X) :=
  let z := labelLookup w names ((is.map u.name).map key)
  match z.value with
  | none => (⟨none,z.work⟩ : Counted (Option (List (List Bool))))
  | some js =>
    let b := a.rows w is js
    ⟨some b.value,z.work+b.work⟩

theorem lookup_spec (w : ℕ) (hx : x.tag.bound ≤ 2^w) (ho : o.items.length ≤ 2^w)
    (key : K ↪ ℕ) (is : List X) :
    let t := a.lookup w (o.items.map key) key is
    t.value = some (is.map (fun i => digits w (x.code i))) ∧
    t.work ≤ (12+2*m)*(finish w (o.items.map key) (u.records key is)).work := by
  have hr : (u.records key is).map Prod.fst = (is.map u.name).map key := by
    simp [records,List.map_map,Function.comp_def]
  obtain ⟨he,_⟩ := labelLookup_spec o key w (is.map u.name)
  obtain ⟨ha,hb⟩ := a.rows_spec w hx ho is
  have hl : (u.records key is).length = is.length := List.length_map _
  simp only [lookup,finish,hr,he,ha,hl]
  refine ⟨trivial,?_⟩
  rw [mul_add (12+2*m)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (hb.trans (by ring_nf; exact le_rfl))

end QLDPCEncoding.AdditiveFFT.LabelQuery.Fields
