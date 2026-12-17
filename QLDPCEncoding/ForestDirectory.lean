import QLDPCEncoding.TreeDirectory
import QLDPCEncoding.ForestSpace

namespace QLDPCEncoding.AdditiveFFT
open EvalTree WireOrder
variable {K : Type} [Fintype K] [DecidableEq K] {m L B k q : ℕ} {D : ℝ}
  {t : K → Task} {o : VisitOrder K}

theorem visitCount (o : VisitOrder K) : o.items.length = Fintype.card K :=
  (labels o).length

theorem levelDirectory {c : LevelCode t q} (hv : volume t ≤ 2^m)
    (h : compileLevel m L B k q t o = some c) :
    c.memory.order.visits ≤ (treeRate L B+13)*(1+2^m+c.memory.order.size) := by
  unfold compileLevel at h
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i hget
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  let W := fun i => (buildTree m L B (t i)).get (hget i)
  have hw := bankJoinCost o (fun i => (W i).preBank)
    (fun i => treeDirectory B (Option.some_get (hget i)).symm)
  have ho : o.items.length ≤ 2^m := (visitCount o).trans_le ((rootsBound t).trans hv)
  have hh := Nat.mul_le_mul_left (treeRate L B) ho
  apply Nat.le_trans hw
  simp only [W,add_mul,mul_add,mul_one]
  omega

omit [Fintype K] [DecidableEq K] in
theorem outputDirectory (i : K) :
    (t i).outputs.order.visits = 1+(t i).outputs.order.size :=
  (masks_cost (t i).order).1

def forestRate (L B r : ℕ) := (treeRate L B+100)*(r+1)

theorem forestDirectory (s : Settings m L B q D) (hk : D = (m:ℝ)/2-k)
    (r : ℕ) (t : K → Task) (o : VisitOrder K) (h : ∀ i, Ready m L B q r D (t i))
    (hv : volume t ≤ 2^m) {p : ForestImage t q}
    (hp : compileForest m L B k q r t o = some p) :
    p.memory.order.visits ≤ forestRate L B r * (1+2^m+p.memory.order.size) := by
  induction r generalizing K with
  | zero =>
    rw [compileForest] at hp
    cases hp
    have hw := bankJoinCost o (fun i => (t i).outputs.append Bank.empty)
      (a := 5) (b := 4) (fun i => by
        change ((t i).outputs.order.append WireOrder.empty).visits ≤
          5+4*((t i).outputs.order.append WireOrder.empty).size
        rw [append_visits,append_size,outputDirectory (t := t)]
        have he : WireOrder.empty.visits = 1 := rfl
        rw [he]; omega)
    have ho : o.items.length ≤ 2^m := (visitCount o).trans_le ((rootsBound t).trans hv)
    apply Nat.le_trans hw
    simp only [terminalImage,terminalBank,forestRate,add_mul]
    omega
  | succ r ih =>
    obtain ⟨a,W,P,A,hl,_⟩ := compileLevel_spec o s hk h
    change compileLevel m L B k q t o = some (checkedLevel a o W P A) at hl
    have hm := levelDirectory hv hl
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
    have ho : o.items.length ≤ 2^m := (visitCount o).trans_le ((rootsBound t).trans hv)
    have hw := bankJoinCost o (fun i => (t i).outputs)
      (a := 1) (b := 1) (fun i => by rw [one_mul]; exact (outputDirectory (t := t) i).le)
    let x := (checkedLevel a o W P A).memory.order
    let y := z.memory.order
    let v := (Bank.family o fun i => (t i).outputs).order
    change ((x.append y).append v).visits ≤
      forestRate L B (r+1)*(1+2^m+((x.append y).append v).size)
    change x.visits ≤ (treeRate L B+13)*(1+2^m+x.size) at hm
    change y.visits ≤ forestRate L B r*(1+2^m+y.size) at hu
    change v.visits ≤ 1+o.items.length + (1*o.items.length + 1*v.size) +
      12*(1+o.items.length+v.size) at hw
    have hr : forestRate L B (r+1) = forestRate L B r + (treeRate L B+100) := by
      unfold forestRate
      rw [Nat.mul_succ]
    simp only [append_visits,append_size,hr,add_mul,mul_add] at hm hu ⊢
    omega

end QLDPCEncoding.AdditiveFFT
