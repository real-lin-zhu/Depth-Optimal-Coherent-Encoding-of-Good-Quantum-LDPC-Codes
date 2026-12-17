import QLDPCEncoding.LabelQuery
import QLDPCEncoding.ProductAddress

namespace QLDPCEncoding.AdditiveFFT.LabelQuery
open BinaryAddress TailEvaluation

def affine (w base stride j : ℕ) : Counted (List Bool) :=
  let z := BinaryAddress.combine w (digits w stride) (digits w j) (digits w base)
  ⟨z.value,z.work+3*w⟩

theorem affine_spec (w base stride j : ℕ) (hj : j < 2^w) :
    (affine w base stride j).value = digits w (base + stride*j) ∧
    (affine w base stride j).work ≤ 10*(1+w)^2 := by
  obtain ⟨ha,hb⟩ := times_spec w w j stride hj
  obtain ⟨hc,hd⟩ := plus_spec w (j*stride) base false
  simp only [affine,BinaryAddress.combine,Counted.bind_value,Counted.bind_work,ha,hc,hd]
  exact ⟨by simp [add_comm,mul_comm],by nlinarith⟩

def affineRows (w : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → Counted (List (List Bool))
  | r::rs,j::js =>
    let a := affine w r.2.1 r.2.2 j
    let b := affineRows w rs js
    ⟨a.value :: b.value,a.work+b.work⟩
  | _,_ => ⟨[],0⟩

def binaryFinish (w : ℕ) (names : List ℕ) (rs : List (ℕ × ℕ × ℕ)) :
    Counted (Option (List (List Bool))) :=
  let z := labelLookup w names (rs.map Prod.fst)
  match z.value with
  | none => ⟨none,z.work⟩
  | some js =>
    let b := affineRows w rs js
    ⟨some b.value,z.work+b.work⟩

variable {K X : Type} [DecidableEq K] {o : VisitOrder K} {x : WireOrder X}

theorem affineRows_spec (u : LabelQuery o x) (key : K ↪ ℕ) (is : List X) (w : ℕ)
    (ho : o.items.length ≤ 2^w) :
    let z := affineRows w (u.records key is) ((is.map u.name).map (WireOrder.labels o).code)
    z.value = is.map (fun i => digits w (x.code i)) ∧ z.work ≤ is.length*(10*(1+w)^2) := by
  induction is with
  | nil => simp [records,affineRows]
  | cons i is ih =>
    have hj : (WireOrder.labels o).code (u.name i) < 2^w :=
      lt_of_lt_of_le ((WireOrder.labels o).tag.encode (u.name i)).isLt ho
    obtain ⟨he,hw⟩ := affine_spec w (u.base i) (u.stride i) _ hj
    rw [u.correct] at he
    obtain ⟨ha,hb⟩ := ih
    simp only [records] at ha hb
    simp only [records,List.map_cons,affineRows,he,ha,List.length_cons,Nat.succ_mul is.length]
    exact ⟨trivial,by omega⟩

theorem binaryFinish_spec (u : LabelQuery o x) (key : K ↪ ℕ) (is : List X) (w : ℕ)
    (ho : o.items.length ≤ 2^w) :
    let z := binaryFinish w (o.items.map key) (u.records key is)
    z.value = some (is.map (fun i => digits w (x.code i))) ∧
    z.work ≤ (finish w (o.items.map key) (u.records key is)).work := by
  have hr : (u.records key is).map Prod.fst = (is.map u.name).map key := by
    simp [records,List.map_map,Function.comp_def]
  obtain ⟨he,_⟩ := labelLookup_spec o key w (is.map u.name)
  obtain ⟨ha,hb⟩ := u.affineRows_spec key is w ho
  have hl : (u.records key is).length = is.length := List.length_map _
  simp only [binaryFinish,finish,hr,he,ha,hl]
  exact ⟨trivial,Nat.add_le_add_left hb _⟩

end QLDPCEncoding.AdditiveFFT.LabelQuery
