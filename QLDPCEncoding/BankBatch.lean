import QLDPCEncoding.IntervalListing
import QLDPCEncoding.CachedPass

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open PrefixAllocation BitListing

def bankUnits (q d r g : ℕ) := r+4*g+3*q+2*d+2

theorem bankBudget_le (w q d r g slots size : ℕ)
    (hs : slots ≤ 3*q) (hc : bankUnits q d r g ≤ size) :
    resolveBudget w g (2*d+1) (slots+g+g) + gateBudget w r g ≤
      bankUnits q d r g * unitBudget w size := by
  unfold bankUnits at *
  have h₁ := gateBudget_le w r g size (by omega)
  have h₂ : Nat.clog 2 (g+(slots+g+g)) ≤ Nat.clog 2 size :=
    Nat.clog_mono_right _ (by omega)
  apply (Nat.add_le_add_left h₁ _).trans
  unfold resolveBudget fetchBudget unitBudget
  have hx : (g+(slots+g+g))*((10*Nat.clog 2 (g+(slots+g+g))+10)*(w+1)) ≤
      (3*g+3*q)*((10*Nat.clog 2 size+10)*(w+1)) :=
    Nat.mul_le_mul (by omega) (by gcongr)
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hx) _) _).trans
  suffices ∀ i : ℕ,
      2*((3*g+3*q)*((10*i+10)*(w+1))) + (g+(2*d+1))*(10*w+10) +
      (r+g+1)*((20*i+50)*(w+1)) ≤
      (r+4*g+3*q+2*d+2)*((20*i+50)*(w+1)) from this _
  intro i
  ring_nf
  omega

variable {m L q depth : ℕ} {D : ℝ} {K : Type} [DecidableEq K]
  {t : K → Task} {n : K → ℕ} (trees : ∀ i, EvalTree m L D (t i) (n i))

/-- A batch with symbolic wires, before assigning ordinals or pool offsets. -/
structure BankBatch (l : List K) (depth : ℕ) where
  order : VisitOrder l.toFinset
  exactOrder : order.items.map Subtype.val = l
  W : ∀ i : l.toFinset, CompiledTree (t i.val)
  built : ∀ i, cachedTree m L (n i.val) (t i.val) = some (W i)
  layers : List (List (CNOT (AdditionWires (Sources (fun i : l.toFinset => trees i.val))
    (FamilyOut (fun i : l.toFinset => t i.val)) (Σ i, (W i).postBank.index.carrier))))
  emitted : batchLayers order W (fun i => n i.val) L depth = ⟨_,layers⟩

variable {b : ℕ} (key : K ↪ ℕ) (num : BatchMemory trees → Fin b)

def bankRate (w size : ℕ) := unitBudget w size + 24*(1+w)^2

def BankBatch.run {l : List K} (a : BankBatch trees l depth) (w : ℕ) :=
  let key' : ↥l.toFinset ↪ ℕ := ⟨fun i => key i.val,fun _ _ e => Subtype.ext (key.injective e)⟩
  let inc := TableStep.includeRows (X := fun i => (trees i).boundary.dst.carrier)
    (Y := fun i => (t i).Out) l
  let z := listBankGates (fun i => (a.W i).postBank) key' inc num w a.order.items a.layers
  let slots := total (fun i => (a.W i).postBank.order.items.length) a.order.items
  -- Table entries, both boundary rows and both endpoint requests.
  (⟨z.value,z.work+(slots+4*a.layers.flatten.length)*(24*(1+w)^2)⟩ : Counted _)

theorem bankBatch_spec {l : List K} {p : TableStep (BatchMemory trees) (Fin (3*q))}
    (h : rowPlacement trees q depth l p) (w size : ℕ)
    (hs : bankUnits q depth l.length p.program.gates ≤ size) :
    ∃ a : BankBatch trees l depth,
      (BankBatch.run trees key num a w).value =
        some (p.program.layers.flatten.map (ends (addr num))) ∧
      (BankBatch.run trees key num a w).work ≤
        bankUnits q depth l.length p.program.gates * bankRate w size := by
  obtain ⟨hd,ks,he,⟨W,A,hW,space,⟨o,rfl,hl⟩,⟨ha,ht,hw⟩,hg,ok⟩,_⟩ := h
  have hh : A.layers.length = 2*depth+1 := by
    change p.program.layers.length = _ at hd
    rwa [hw,CNOT.embedLayers_depth] at hd
  rw [hh,show (2*depth+1)/2 = depth by omega] at hl
  let key' : ↥l.toFinset ↪ ℕ := ⟨fun i => key i.val,fun _ _ e => Subtype.ext (key.injective e)⟩
  let inc := TableStep.includeRows (X := fun i => (trees i).boundary.dst.carrier)
    (Y := fun i => (t i).Out) l
  obtain ⟨hv,hc⟩ := listBankGates_spec (fun i => (W i).postBank) key' inc num w o.items ha A.layers
  obtain ⟨hy,hb⟩ := ok w b key' num
  refine ⟨⟨o,he,W,fun i => (cachedTree_eq ..).trans (hW i),A.layers,hl⟩,hv.trans hy,?_⟩
  unfold bankRate
  rw [Nat.mul_add]
  apply Nat.add_le_add
  case h₂ =>
    apply Nat.mul_le_mul_right
    change total (fun i => (W i).postBank.order.items.length) o.items +
      4*A.layers.flatten.length ≤ _
    simp only [WireOrder.length,hg,bankUnits]
    omega
  apply hc.trans
  apply (Nat.add_le_add_left hb _).trans
  have hk : o.items.length = l.length := by simpa using congrArg List.length he
  rw [hg,hh,hk]
  exact bankBudget_le _ _ _ _ _ _ _ space hs

end QLDPCEncoding.AdditiveFFT.EvalTree
