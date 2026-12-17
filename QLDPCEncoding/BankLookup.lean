import QLDPCEncoding.WireBank
import QLDPCEncoding.ResolveRows
import QLDPCEncoding.BatchGates
import Mathlib.Data.Nat.Pairing

namespace QLDPCEncoding.AdditiveFFT
open BitListing PrefixAllocation

variable {K I J M : Type} {b : ℕ} (banks : K → Bank) (key : K ↪ ℕ)

abbrev Scratch := Σ i, (banks i).index.carrier
abbrev Port := ℕ ⊕ Scratch banks

def portKey : Port banks ↪ ℕ where
  toFun
    | .inl n => Nat.pair 0 n
    | .inr ⟨i,x⟩ => Nat.pair (key i + 1) ((banks i).order.tag.encode x).val
  inj' := by
    rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h
    · exact congrArg Sum.inl (Nat.pair_eq_pair.mp h).2
    · exact False.elim (Nat.zero_ne_add_one _ (Nat.pair_eq_pair.mp h).1)
    · exact False.elim (Nat.succ_ne_zero _ (Nat.pair_eq_pair.mp h).1)
    · obtain rfl : i = j := key.injective (Nat.succ.inj (Nat.pair_eq_pair.mp h).1)
      exact congrArg Sum.inr (congrArg (Sigma.mk i)
        ((banks i).order.tag.encode.injective (Fin.ext (Nat.pair_eq_pair.mp h).2)))

def portName : Port banks → ℕ × ℕ
  | .inl n => (0,n)
  | .inr ⟨i,x⟩ => (key i + 1, ((banks i).address x).val)

def port (e : I ⊕ J ↪ M) (num : M → Fin b) :
    AdditionWires I J (Scratch banks) → Port banks
  | .inl i => .inl (num (e (.inl i))).val
  | .inr (.inl j) => .inl (num (e (.inr j))).val
  | .inr (.inr p) => .inr p

theorem port_name (e : I ⊕ J ↪ M) (num : M → Fin b) (x : AdditionWires I J (Scratch banks)) :
    portName banks key (port banks e num x) =
      name key (fun i => Fintype.card (banks i).index.carrier)
        (fun i => (banks i).address) e num x := by
  rcases x with i|j|⟨k,w⟩ <;> rfl

def bankRows (i : K) : List ((ℕ × ℕ) × ℕ) :=
  (banks i).order.items.zipIdx.map fun p =>
    ((key i+1,p.2),portKey banks key (.inr ⟨i,p.1⟩))

theorem bankRows_eq (i : K) :
    bankRows banks key i = (banks i).order.items.map fun x =>
      (portName banks key (.inr ⟨i,x⟩),portKey banks key (.inr ⟨i,x⟩)) := by
  apply List.ext_getElem
  · simp [bankRows]
  intro j hj hj'
  have ht : j < (banks i).order.items.length := by simpa using hj'
  simp only [bankRows,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  exact congrArg (fun z => ((key i+1,z),portKey banks key (.inr ⟨i,(banks i).order.items[j]⟩)))
    (congrArg Fin.val ((banks i).order.position.apply_symm_apply ⟨j,ht⟩)).symm

def boundaryRow (x : Port banks) : (ℕ × ℕ) × ℕ :=
  let a := Sum.elim id (fun _ => 0) x
  ((0,a),Nat.pair 0 a)

def portTable (ks : List K) (rows : List (List (Port banks × Port banks))) :=
  ks.flatMap (bankRows banks key) ++
    rows.flatten.map (fun p => boundaryRow banks p.1) ++
    rows.flatten.map (fun p => boundaryRow banks p.2)

def translatePorts (w : ℕ) (ks : List K) (rows : List (List (Port banks × Port banks))) :=
  resolveRows w (portKey banks key) (portTable banks key ks rows) rows

theorem translatePorts_spec (w : ℕ) (ks : List K) (ha : ∀ i, i ∈ ks)
    (rows : List (List (Port banks × Port banks))) :
    let z := translatePorts banks key w ks rows
    z.value = some (rows.map (List.map fun p => (portName banks key p.1,portName banks key p.2))) ∧
    z.work ≤ resolveBudget w rows.flatten.length rows.length
      ((ks.map fun i => (banks i).order.items.length).sum + rows.flatten.length + rows.flatten.length) := by
  let f := Function.extend (portKey banks key) (portName banks key) (fun _ => (0,0))
  have hf (x : Port banks) : f (portKey banks key x) = portName banks key x :=
    (portKey banks key).injective.extend_apply _ _ _
  have hb (x : Port banks) : (boundaryRow banks x).1 = f (boundaryRow banks x).2 := by
    cases x with
    | inl n => exact (hf (.inl n)).symm
    | inr p => exact (hf (.inl 0)).symm
  have hs : ∀ y ∈ portTable banks key ks rows, y.1 = f y.2 := by
    intro y hy
    simp only [portTable,List.mem_append,List.mem_flatMap,bankRows_eq,List.mem_map] at hy
    rcases hy with (⟨i,_,x,_,rfl⟩|⟨p,_,rfl⟩)|⟨p,_,rfl⟩
    · exact (hf (.inr ⟨i,x⟩)).symm
    · exact hb _
    · exact hb _
  have hit (x : Port banks) (hx : boundaryRow banks x ∈ portTable banks key ks rows) :
      (f (portKey banks key x),portKey banks key x) ∈ portTable banks key ks rows := by
    rw [hf]
    rcases x with n|⟨i,x⟩
    · exact hx
    simp only [portTable,List.mem_append]
    exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨i,ha i,by
      rw [bankRows_eq]
      exact List.mem_map.mpr ⟨x,(banks i).order.all x,rfl⟩⟩))
  have he := resolveRows_spec w (portKey banks key) _ rows f hs (by
    intro p hp
    constructor
    · exact hit _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨p,hp,rfl⟩)))
    · exact hit _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  simpa only [translatePorts,hf,portTable,List.length_append,List.length_map,List.length_flatMap,
    Function.comp_def,bankRows,List.length_zipIdx] using he

end QLDPCEncoding.AdditiveFFT
