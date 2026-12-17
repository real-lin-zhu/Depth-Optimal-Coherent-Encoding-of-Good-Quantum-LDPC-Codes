import QLDPCEncoding.TreeSpace
import QLDPCEncoding.CompileForest

namespace QLDPCEncoding.AdditiveFFT
open EvalTree
variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q : ℕ} {D : ℝ}
  {t : K → Task} {o : VisitOrder K}

theorem rootsBound (t : K → Task) : Fintype.card K ≤ volume t := by
  simpa [volume] using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : K => 1) (g := fun i => (t i).volume)
    (fun i _ => Nat.one_le_two_pow))

def forestFactor (m B : ℕ) := 2^m * treeFactor m B

theorem levelSpace {c : LevelCode t q} (a : ∀ i, EvalTree m L D (t i) B)
    (hm : ∀ i, (t i).dim ≤ m) (hv : volume t ≤ 2^m)
    (h : compileLevel m L B k q t o = some c) :
    c.memory.order.Fits (forestFactor m B) := by
  unfold compileLevel at h
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i hget
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  let W := fun i => (buildTree m L B (t i)).get (hget i)
  have hw (i : K) : (W i).preBank.order.Fits (treeFactor m B) :=
    (generatedSpace (a i) (Option.some_get (hget i)).symm).1.mono
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hm i))))
  exact (familySpace o (fun i => (W i).preBank) hw).mono
    (Nat.mul_le_mul_right _ ((rootsBound t).trans hv))

theorem forestSpace (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (h : ∀ i, Ready m L B q r D (t i))
    (hv : volume t ≤ 2^m) {p : ForestImage t q}
    (hp : compileForest m L B k q r t o = some p) :
    p.memory.order.Fits (forestFactor m B) := by
  have hb : Fintype.card K * 1 ≤ forestFactor m B :=
    Nat.mul_le_mul ((rootsBound t).trans hv) Nat.one_le_two_pow
  induction r generalizing K with
  | zero =>
    rw [compileForest] at hp
    cases hp
    exact (familySpace o (fun i => (t i).outputs.append Bank.empty)
      (fun i => (WireOrder.denseMasks (t i).order).append WireOrder.fitsEmpty)).mono hb
  | succ r ih =>
    obtain ⟨a,W,P,A,hl,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at hl
    have hm := levelSpace a (fun i => (h i).1) hv hl
    rw [compileForest] at hp
    split at hp
    · contradiction
    rename_i c he
    obtain rfl := Option.some.inj (he.symm.trans hl)
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hp
    have hn : volume (nextFamily a).task ≤ 2^m := by
      have := familyShrink a s h
      omega
    have hu := ih _ (nextOrder a o) (familyReady a h) hn hz
      (Nat.mul_le_mul ((rootsBound _).trans hn) Nat.one_le_two_pow)
    have ho := (familySpace o (fun i => (t i).outputs)
      (fun i => WireOrder.denseMasks (t i).order)).mono hb
    exact (hm.append hu).append ho

end QLDPCEncoding.AdditiveFFT
