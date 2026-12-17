import QLDPCEncoding.EdgeCatalog
import QLDPCEncoding.ScannedElimination
import QLDPCEncoding.MeteredAddress

namespace QLDPCEncoding.AddressLevel.Meter
open AddressOps.Edge BinaryKernelElimination
variable {I C : Type} {B : AddressLevel I} (M : Meter B)
  {a c : ℕ} (u : Fin a ≃ I) (w : Fin c ≃ C) (P : Matrix C I Bit)
attribute [local instance] AddressLevel.eqX
local notation "E" => B.edgeIndices u
local notation "F" => B.checkIndices w
local notation "T" => basis B.ops E F B.label P

open OrderedTranslationTerms
variable {h : ℕ} (G : GroupEnumeration B h)

def checkList :=
  enumerate finTwoEquiv ×ˢ (enumerate w ×ˢ G.scan.value)

theorem checkList_eq : checkList w G = enumerate F := by
  rw [checkList,G.scan_eq,checkIndices,enumerate_prod,enumerate_prod]

theorem catalog_length : (G.edgeCatalog u B.n).value.length = a*B.n := by
  rw [(G.edgeCatalog_spec u B.n Nat.lt_two_pow_self.le).1]
  simp [enumerate]

def entryAt (r : Bool × C × B.X) (e : I × B.X) : Counted Bit := do
  let g ← M.label e.1
  let y ← M.inv g
  let z ← M.mul r.2.2 y
  let test ← G.compareBits B.n e.2 (if r.1 then z else r.2.2)
  (⟨if test then P r.2.1 e.1 else 0,5⟩ : Counted _)

def rowAt (r : Bool × C × B.X) : Counted (Word (a*B.n)) :=
  let z := Counted.scan (G.edgeCatalog u B.n).value (M.entryAt P G r)
  have hl : z.value.length = a*B.n := by
    unfold z
    rw [Counted.scan_value,List.length_map,catalog_length]
  ⟨⟨z.value.toArray,by simpa using hl⟩,z.work⟩

theorem rowAt_eq (r : Bool × C × B.X) :
    (M.rowAt u P G r).value = Vector.ofFn (fun j => entry B.ops B.label P r (E j)) := by
  have hc := G.compareBits_spec B.n Nat.lt_two_pow_self.le
  apply Vector.ext
  intro i hi
  simp [rowAt,Counted.scan_value,(G.edgeCatalog_spec u B.n Nat.lt_two_pow_self.le).1,
    enumerate,entryAt,Counted.bind_value,(M.label_spec _).1,(M.inv_spec _).1,
    (M.mul_spec _ _).1,(hc _ _).1,entry]

def compareCost (h q : ℕ) := 2*digitBudget h q+(4*q+1)

def catalogCost (n m h q : ℕ) :=
  scanCost h q q + m*(2*q+3) + m*(scanCost h q q+n*(2*q+2))

def catalogWork {c : ℕ} :=
  G.scan.work + 2*(c*B.n)*(2*B.n+3) + 2*(c*B.n)*(G.edgeCatalog u B.n).work

theorem catalogWork_le : catalogWork (c := c) u G ≤ catalogCost (a*B.n) (2*(c*B.n)) h B.n := by
  exact Nat.add_le_add (Nat.add_le_add_right (G.scan_le B.n Nat.lt_two_pow_self.le) _)
    (Nat.mul_le_mul_left _ (G.edgeCatalog_spec u B.n Nat.lt_two_pow_self.le).2)

def prepare : Counted (State (a*B.n)) := do
  let rs ← Counted.scan (checkList w G) (M.rowAt u P G)
  let z := scanKernel rs
  (⟨z.value,z.work+catalogWork (c := c) u G⟩ : Counted _)

def prepCost (n m b h q : ℕ) :=
  m*(n*(3*b+compareCost h q+5)) + (n*n+n*(n+1)+m*scanRowBudget n+catalogCost n m h q)

theorem prepare_spec :
    (M.prepare u w P G).value = T ∧
    (M.prepare u w P G).work ≤ prepCost (a*B.n) (2*(c*B.n)) M.bound h B.n := by
  have hc := G.compareBits_spec B.n Nat.lt_two_pow_self.le
  have e : (Counted.scan (checkList w G) (M.rowAt u P G)).value =
      rows B.ops E F B.label P := by
    simp only [Counted.scan_value,rowAt_eq,checkList_eq,enumerate,List.map_map]
    rfl
  rw [prepare,Counted.bind_value,Counted.bind_work,e]
  refine ⟨(scanKernel_spec _).1.trans (kernelScan_spec _).1.symm,Nat.add_le_add ?_ ?_⟩
  · apply (Counted.scan_work_le _ _ (a*B.n*(3*M.bound+compareCost h B.n+5)) ?_).trans_eq
      (by simp [checkList_eq,enumerate])
    intro i _
    unfold rowAt
    dsimp only
    apply (Counted.scan_work_le _ _ (3*M.bound+compareCost h B.n+5) ?_).trans_eq (by rw [catalog_length])
    intro j _
    simp only [entryAt,Counted.bind_work,Counted.bind_value]
    apply (Nat.add_le_add (M.label_spec _).2 (Nat.add_le_add (M.inv_spec _).2
      (Nat.add_le_add (M.mul_spec _ _).2 (Nat.add_le_add_right (hc _ _).2 _)))).trans
    exact le_of_eq (by unfold compareCost; ring)
  · dsimp only
    rw [(scanKernel_spec _).2]
    simp only [rows,List.length_map,List.length_finRange]
    exact Nat.add_le_add_left (catalogWork_le u G) _

theorem dimension : (T).size ≤ a*B.n := by
  unfold basis
  rw [(kernelScan_spec _).1]
  exact kernelColumns_size_le _

end QLDPCEncoding.AddressLevel.Meter
