import QLDPCEncoding.ForestWords
import QLDPCEncoding.TailSolver

namespace QLDPCEncoding.TailProjection
open AdditiveFFT TailEvaluation DegreeCorrection
variable {I : Type} [Fintype I] [DecidableEq I] {m k : ℕ}
    (E : Finset (Finset I)) (order : Fin m ≃ I)

def upperWords : ScratchWords (upperBank E order).order 8 :=
  let b := WireOrder.raw (dualOrder E (supportOrder order E)) inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ dual E))
  let u : ScratchWords b 3 :=
    ⟨fun w i => (ScratchWords.mask order).run w i.1,
     fun w hw i => (ScratchWords.mask order).spec w hw i.1⟩
  u.append (u.append (ScratchWords.empty (c := 0)))

theorem coordinateWords (plan : TailPlan E k) (hm : 2 ≤ m)
    (hd : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-k)
    {y : EvalTree.AdderImage E (Finset I)} (hy : coordinateLayers E order plan = some y) :
    Nonempty (ScratchWords y.1.order (72+18*m)) := by
  cases plan with
  | high =>
    cases hy
    exact ⟨(upperWords E order).widen (by omega)⟩
  | low =>
    unfold coordinateLayers forwardLayers at hy
    dsimp only at hy
    split at hy
    next hl =>
      obtain ⟨_,hs,_,_⟩ := integerParameters (by omega : 1 ≤ m) hl rfl hd
      have hb : intervalRounds m k ≤ m :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < (Nat.clog 2 (m+2))^3)).trans hs
      unfold fastLayers at hy
      split at hy
      · obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
        obtain ⟨a⟩ := EvalTree.sliceWords hz
        exact ⟨((ScratchWords.activeMask order k).append
          ((ScratchWords.empty (c := 0)).append a)).widen (by omega)⟩
      · contradiction
    · cases hy
      exact ⟨ScratchWords.empty⟩

end QLDPCEncoding.TailProjection
