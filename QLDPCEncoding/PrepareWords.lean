import QLDPCEncoding.ChannelWords
import QLDPCEncoding.ScratchTree

namespace QLDPCEncoding.AdditiveFFT
open WireOrder TailEvaluation BinaryAddress
namespace ScratchWords
variable {X K : Type} {T : K → Type} {c d : ℕ}

def activeMask {n : ℕ} [Fintype X] [DecidableEq X] (e : Fin n ≃ X) (r : ℕ) :
    ScratchWords (WireOrder.active e r) 3 :=
  ⟨fun w i => (mask e).run w i.1,fun w hw i => (mask e).spec w hw i.1⟩

def index {n : ℕ} (e : Fin n ≃ X) : ScratchWords (numbered e) 1 :=
  ⟨fun w i => ⟨digits w (e.symm i).val,w⟩,fun _ _ _ => ⟨rfl,by dsimp only; nlinarith⟩⟩

def familyWith [DecidableEq K] {o : WireOrder K} (parent : ScratchWords o d) {f : ∀ i, WireOrder (T i)}
    (a : ∀ i, ScratchWords (f i) c) : ScratchWords (WireOrder.family o f) (c+d+10) :=
  let b := (o.items.map fun i => (f i).tag.bound).foldr max 0
  ⟨fun w x =>
    let z := (a x.1).run w x.2
    let u := parent.run w x.1
    let r := BinaryAddress.combine w (digits w b) u.value z.value
    ⟨r.value,z.work+u.work+r.work+w⟩,by
    rintro w hw ⟨i,x⟩
    change o.tag.bound*b ≤ 2^w at hw
    have hl : (f i).tag.bound ≤ b := WireTag.leMax (List.mem_map.mpr ⟨i,o.all i,rfl⟩)
    have hx := ((f i).tag.encode x).isLt
    have hi := (o.tag.encode i).isLt
    have ho : o.code i < 2^w := hi.trans_le ((Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans hw)
    obtain ⟨hu,hv⟩ := parent.spec w ((Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans hw) i
    obtain ⟨he,hc⟩ := (a i).spec w (hl.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hw)) x
    obtain ⟨ha,hb⟩ := LabelQuery.affine_spec w ((f i).code x) b _ ho
    dsimp only [LabelQuery.affine] at ha hb
    dsimp only
    rw [he,hu]
    exact ⟨ha,by rw [add_mul,add_mul]; omega⟩⟩

def localWords {Y : Type} {n k : ℕ} (e : Fin n ≃ X) (v : Fin k ≃ Y) (p : ℕ) :
    ScratchWords (localSpace (numbered e) (numbered v) p) 22 :=
  ((index e).masked p).append ((void _).append
    (((index v).masked p).append ((empty (c := 0)).append (void _))))

def coefficientWords {U R S : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
    {n : ℕ} (ord : RowOrders U R) (cols : Fin n ≃ S) (a : R → U) (r p : ℕ) :
    ScratchWords (coefficients ord cols a r p) 35 :=
  familyWith (activeMask ord.vars r) fun i =>
    localWords ord.rows (Suffix.childOrder ord.rows cols a i.val) p

end ScratchWords

variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m p r L : ℕ} {t : Task}

theorem classPrepareWords {ord : RowOrders U R} {c : ClassLayers U R m r}
    (h : classLayers ord m p r = some c) : Nonempty (ScratchWords c.temps 35) := by
  unfold classLayers at h
  split at h
  · cases h
    exact ⟨ScratchWords.empty⟩
  split at h
  · unfold fieldClass at h
    split at h
    · cases h
      exact ⟨ScratchWords.coefficientWords _ _ _ _ _⟩
    · contradiction
  · contradiction

set_option maxHeartbeats 800000 in
theorem nodePrepareWords {c : ConnectedNode t} (h : buildNode m L t = some c) :
    Nonempty (ScratchWords c.temps 45) := by
  unfold buildNode at h
  split at h
  next ht =>
    unfold nodeLayers at h
    dsimp only at h
    rw [DegreeCache.cache_eq] at h
    unfold assembleOptions at h
    split at h
    next ok =>
      cases h
      let P := Fin (10*L)
      have hs (i : Degree P t.cap) := classPrepareWords (Option.some_get (ok i)).symm
      exact ⟨ScratchWords.family _ (fun i => Classical.choice (hs i))⟩
    · contradiction
  · contradiction

theorem treePrepareWords (n : ℕ) {c : CompiledTree t} (h : buildTree m L n t = some c) :
    Nonempty (ScratchWords c.preBank.order (50+14*n)) := by
  induction n generalizing t with
  | zero =>
    rw [buildTree] at h
    cases h
    exact ⟨ScratchWords.empty⟩
  | succ n ih =>
    rw [buildTree] at h
    obtain ⟨s,hs,hc⟩ := Option.bind_eq_some_iff.mp h
    unfold collectChildren at hc
    split at hc
    case isFalse => contradiction
    rename_i ok
    cases hc
    obtain ⟨a⟩ := nodePrepareWords hs
    have hy (j : s.labels.carrier) : Nonempty (ScratchWords
        ((if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)).get (ok j)).preBank.order (50+14*n)) := by
      have he := Option.some_get (ok j)
      generalize (if s.stop j then some (CompiledTree.leaf (s.children j))
        else buildTree m L n (s.children j)).get (ok j) = v at he ⊢
      dsimp only at he
      split at he
      · cases he
        exact ⟨ScratchWords.empty⟩
      · exact ih he.symm
    let b := ScratchWords.family (labels s.visit) (fun j => Classical.choice (hy j))
    let g := ScratchWords.family (labels s.visit) (T := fun i => (s.children i).In)
      (fun i => ScratchWords.activeMask (s.children i).order (s.children i).cap)
    exact ⟨((g.append a).append b).widen (by omega)⟩

end QLDPCEncoding.AdditiveFFT
