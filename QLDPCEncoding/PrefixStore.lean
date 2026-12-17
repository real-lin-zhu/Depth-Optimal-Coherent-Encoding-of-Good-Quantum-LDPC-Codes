import QLDPCEncoding.BitStore
import QLDPCEncoding.OffsetStream
import QLDPCEncoding.AddressDigits

namespace QLDPCEncoding.AdditiveFFT.VisitIndex
open TailEvaluation BinaryAddress

/-- Attach a counter word to each local label in a single pass. -/
def labelRows (w n : ℕ) : Counted (List (List Bool)) :=
  let r := enumerateBits n (digits w 0)
  ⟨r.value,w+r.work+n*(w+1)⟩

theorem labelRows_work (w n : ℕ) :
    (labelRows w n).work ≤ w+1+n*(3*w+4) := by
  unfold labelRows
  dsimp only
  nlinarith only [(enumerateBits_spec w n 0).2]

theorem labelRows_spec {K : Type} {o : VisitOrder K} (a : VisitIndex o) (w : ℕ) :
    (labelRows w o.items.length).value = o.items.map (fun i => digits w (a.rank i)) := by
  change (enumerateBits _ _).value = _
  rw [(enumerateBits_spec w o.items.length 0).1]
  have h : o.items.map a.rank = List.range o.items.length := a.exactOrder
  rw [← h]
  simp [List.map_map,Function.comp_def]

/-- One binary address tree per bit position of a prefix. -/
def storeColumns (w : ℕ) : ℕ → List (List Bool) → Counted (List BitStore)
  | 0,_ => ⟨[],1⟩
  | n+1,rows =>
    let x := BitStore.load w 0 (rows.map fun r => if r.headD false then 1 else 0)
    let y := storeColumns w n (rows.map List.tail)
    ⟨x.value::y.value,x.work+4*rows.length+2+y.work⟩

def readColumns (key : List Bool) : List BitStore → Counted (List Bool)
  | [] => ⟨[],1⟩
  | t::ts =>
    let x := t.read key
    let y := readColumns key ts
    ⟨decide (x.value = 1)::y.value,x.work+2+y.work⟩

theorem storeColumns_work (w n : ℕ) (rows : List (List Bool)) :
    (storeColumns w n rows).work = 1+n*(rows.length*(4*w+7)+3) := by
  induction n generalizing rows with
  | zero => simp [storeColumns]
  | succ n ih =>
    simp only [storeColumns,BitStore.load_work,ih,List.length_map]
    ring

theorem readColumns_spec (w n : ℕ) (rows : List (List Bool)) (hw : rows.length ≤ 2^w)
    (i : ℕ) (hi : i < rows.length) (hl : rows[i].length = n) :
    let t := readColumns (digits w i) (storeColumns w n rows).value
    t.value = rows[i] ∧ t.work = 1+n*(w+3) := by
  induction n generalizing rows with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]
    exact ⟨rfl,by simp [storeColumns,readColumns]⟩
  | succ n ih =>
    have h := BitStore.load_get w 0
      (rows.map fun r => if r.headD false then (1 : Bit) else 0)
      (by simpa) i (by simpa)
    simp only [Nat.zero_add,List.getElem_map,BitStore.get] at h
    obtain ⟨he,hc⟩ := ih (rows.map List.tail) (by simpa) (by simpa)
      (by simp [hl])
    simp only [storeColumns,readColumns,h,he,hc,List.getElem_map,BitStore.read_work,
      digitLength]
    constructor
    · generalize rows[i] = r at hl ⊢
      cases r with
      | nil => simp at hl
      | cons b bs => cases b <;> simp
    · ring

end QLDPCEncoding.AdditiveFFT.VisitIndex
