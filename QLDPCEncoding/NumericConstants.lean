import QLDPCEncoding.MaskPath
import QLDPCEncoding.NumericTable
import QLDPCEncoding.ColumnProgram

namespace QLDPCEncoding.InverseListing
open TailProjection AdditiveFFT TailEvaluation

variable {r n d m : ℕ} {I G J : Type} [Group G] [DecidableEq G] [DecidableEq I]
    (jo : Fin d ≃ J) (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (a : Arithmetic G) (place : J → Finset (Fin m) → Counted (I × G))
    (ts : List (TranslationTerm I I G))

def numericTransform (v : Vector Bit (d*d*2^Fintype.card (Fin m))) :
    Counted (J → J → Bits (Finset (Fin m))) := do
  let t ← numericTables v
  let data := headers t
  return fun i j s =>
    (channelRead (cardOrder (Equiv.refl (Fin m))) data
      (jo.symm i).val (jo.symm j).val s true).value

theorem numericTransform_spec (v : Vector Bit (d*d*2^Fintype.card (Fin m))) :
    (numericTransform jo v).value = (transform jo v).value ∧
    (numericTransform jo v).work ≤ d*d*blockCost d m := by
  constructor
  · funext i j s
    apply (channelRead_spec (cardOrder (Equiv.refl (Fin m))) (numericTables v).value
      (jo.symm i) (jo.symm j) s true).1.trans
    simp only [if_true,maskIndex_compl]
    exact congrArg (fun x : Option Bit => x.getD 0) (numericTables_lookup jo v i j s)
  · simpa only [numericTransform,Counted.bind_work,Counted.pure_work,Nat.add_zero] using
      numericTables_work jo v

def numericConstants (q w : ℕ) : Counted (Option (J → J → Bits (Finset (Fin m)))) := do
  let data ← measuredColumns a order rows ts m (periods r q)
  let keys ← requests jo order rows a place
  let result ← gatherBits w data (fun i => keys[i])
  match result with
  | none => pure none
  | some v => some <$> numericTransform jo v

theorem numericConstants_spec (q w : ℕ) :
    let out := numericConstants jo order rows a place ts q w
    let ref := constants jo order rows a place ts q w
    out.value = ref.value ∧ out.work ≤ ref.work + d*d*blockCost d m := by
  unfold numericConstants constants
  dsimp only [Counted.bind_value,Counted.bind_work]
  generalize (gatherBits w _ _).value = v
  cases v with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some v =>
    obtain ⟨he,hw⟩ := numericTransform_spec jo v
    simp only [Counted.map_value,Counted.map_work,he]
    exact ⟨trivial,by omega⟩

theorem transformBudget_le {q : ℕ} (hr : r ≤ m) (hq : q ≤ m) :
    r*q*(r*q)*blockCost (r*q) m ≤ 2^m*q*(1+m)^5*50 := by
  have hu : r ≤ 1+m := hr.trans (Nat.le_add_left _ _)
  have hv : q ≤ 1+m := hq.trans (Nat.le_add_left _ _)
  calc
    _ ≤ r*q*(r*q)*(2^m*(50*(1+m)^2)) :=
      Nat.mul_le_mul_left _ (blockCost_bound _ _ (Nat.mul_le_mul hr hq))
    _ = 2^m*q*(r*r*q)*(50*(1+m)^2) := by ring
    _ ≤ 2^m*q*((1+m)*(1+m)*(1+m))*(50*(1+m)^2) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul hu hu) hv))
    _ = _ := by ring

end QLDPCEncoding.InverseListing
