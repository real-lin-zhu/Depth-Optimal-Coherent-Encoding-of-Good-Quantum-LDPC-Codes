import QLDPCEncoding.ScannedLabel

namespace QLDPCEncoding.AddressLevel.Meter
open AddressOps.Edge BinaryKernelElimination
variable {I C : Type} {B : AddressLevel I} (M : Meter B)
  {a c : ℕ} (u : Fin a ≃ I) (w : Fin c ≃ C) (P : Matrix C I Bit)
attribute [local instance] AddressLevel.eqX
local notation "E" => B.edgeIndices u
local notation "F" => B.checkIndices w
local notation "T" => basis B.ops E F B.label P

open BinaryAddress GroupEnumeration

def scannedBound (h n d w q b : ℕ) :=
  d*rowCost h n d w b + b + (keyBudget h w + d*readBudget n w 1) + (3*d+2) +
  d*d*(scanCost h w q+n*(2*w+2))

private theorem scanWidth (n q : ℕ) : n ≤ 2^(n+q) :=
  (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le

def storedLevel (S : State (a*B.n)) : AddressLevel (Bool × Bool × I) :=
  { X := Pair S B.X
    eqX := inferInstanceAs (DecidableEq (Bits (Fin S.size) × B.X))
    n := 2^S.size*B.n
    order := finProdFinEquiv.symm.trans (finFunctionFinEquiv.symm.prodCongr B.order)
    ops := liftOps B.ops E S
    label := liftedLabel B.ops E B.label S }

def catalogAction {h : ℕ} (G : GroupEnumeration B h) (S : State (a*B.n))
    (x : B.X) (v y : Bits (Fin S.size)) :=
  let t := M.scannedAction G u S (a*B.n+B.n) x v y
  let q := G.edgeCatalog u (a*B.n+B.n)
  (⟨t.value,t.work+S.size*S.size*q.work⟩ : Counted _)

theorem catalogAction_spec {h : ℕ} (G : GroupEnumeration B h) (S : State (a*B.n))
    (hd : S.size ≤ a*B.n) (x : B.X) (v y : Bits (Fin S.size)) :
    let t := M.catalogAction u G S x v y
    let w := a*B.n+B.n
    t.value = (fun i => (CayleyEdgeCoordinates.multiplyAdd (action B.ops E S x) v y).value[i]) ∧
      t.work ≤ S.size*rowCost h (a*B.n) S.size w M.bound +
        S.size*S.size*(scanCost h w B.n+a*B.n*(2*w+2)) := by
  have hq : B.n ≤ 2^(a*B.n+B.n) := (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  have ht := M.scannedAction_spec G u S (a*B.n+B.n) (scanWidth _ _) (hd.trans (scanWidth _ _)) x v y
  exact ⟨ht.1,Nat.add_le_add ht.2 (Nat.mul_le_mul_left _ (G.edgeCatalog_spec u _ hq).2)⟩

/-- A scan-based replacement for the extension meter. The columns are
supplied by preparation. The bound reserves one catalog scan per cell,
even if the implementation shares the catalog. -/
def scannedExtension {h : ℕ} (G : GroupEnumeration B h)
    (S : State (a*B.n)) (hd : S.size ≤ a*B.n) : Meter (storedLevel (B := B) u S) where
  bound := scannedBound h (a*B.n) S.size (a*B.n+B.n) B.n M.bound
  mul x y := do
    let v ← M.catalogAction u G S x.2 x.1 y.1
    let z ← M.mul x.2 y.2
    return (v,z)
  inv x := do
    let z ← M.inv x.2
    let v ← M.catalogAction u G S z 0 x.1
    return (v,z)
  label i := do
    let z ← M.label i.2.2
    let y ← scannedLabel G u S (a*B.n+B.n) i.2.2
    (⟨if i.1 then (if i.2.1 then (y,B.ops.unit) else (0,z)) else (0,B.ops.unit),
      3*S.size+2⟩ : Counted _)
  mul_spec x y := by
    simp only [Counted.bind_value,Counted.bind_work,Counted.pure_work,Counted.pure_value,
      Nat.add_zero]
    have h := M.catalogAction_spec u G S hd x.2 x.1 y.1
    refine ⟨?_,(Nat.add_le_add h.2 (M.mul_spec _ _).2).trans (by unfold scannedBound; omega)⟩
    rw [h.1,(M.mul_spec _ _).1]
    rfl
  inv_spec x := by
    simp only [Counted.bind_value,Counted.bind_work,Counted.pure_work,Counted.pure_value,
      Nat.add_zero,(M.inv_spec _).1]
    have h := M.catalogAction_spec u G S hd (B.ops.inv x.2) 0 x.1
    refine ⟨?_,(Nat.add_le_add (M.inv_spec _).2 h.2).trans (by unfold scannedBound; omega)⟩
    rw [h.1]
    rfl
  label_spec i := by
    have ht := scannedLabel_spec G u S (a*B.n+B.n) (scanWidth _ _) i.2.2
    simp only [Counted.bind_value,Counted.bind_work,(M.label_spec _).1,ht.1]
    refine ⟨rfl,(Nat.add_le_add (M.label_spec _).2 (Nat.add_le_add_right ht.2 _)).trans ?_⟩
    unfold scannedBound
    omega

/-- Transport the prepared data along the correctness theorem. The
executable extension closes over S, including its columns and free list. -/
def usePrepared {h : ℕ} (G : GroupEnumeration B h) (S : State (a*B.n))
    (he : S = T) : Meter (B.extend u w P) :=
  let hd : S.size ≤ a*B.n := he.symm ▸ dimension (B := B) u w P
  let e : storedLevel (B := B) u S = B.extend u w P :=
    congrArg (storedLevel (B := B) u) he
  e ▸ M.scannedExtension u G S hd

theorem usePrepared_bound {h : ℕ} (G : GroupEnumeration B h) (S : State (a*B.n))
    (he : S = T) :
    (M.usePrepared u w P G S he).bound =
      scannedBound h (a*B.n) (T).size (a*B.n+B.n) B.n M.bound := by
  subst S
  rfl

end QLDPCEncoding.AddressLevel.Meter
