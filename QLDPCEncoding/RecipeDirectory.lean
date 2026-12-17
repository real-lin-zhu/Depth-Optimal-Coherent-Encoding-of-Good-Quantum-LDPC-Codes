import QLDPCEncoding.CompileDirectory
import QLDPCEncoding.RecipeCompiler

namespace QLDPCEncoding.AddressLevel
open AddressOps.Edge FastLine
attribute [local instance] eqX

variable {I A C : Type} [Fintype I] [DecidableEq I] {r a c t level : ℕ}

def Instructions.Directory {B : AddressLevel A} (v : Instructions I B t level) : Prop :=
  letI := v.finite
  v.call.Directory level

variable [Nonempty I] (rows : Fin r ≃ I)

theorem Instructions.extend_directory {B : AddressLevel A}
    (v : Instructions I B t level) (u : Fin a ≃ A) (w : Fin c ≃ C)
    (P : Matrix C A Bit) (ha : 2*c+1 ≤ a) (hv : v.Directory) :
    (v.extend u w P ha rows).Directory := by
  let _ := v.finite
  let _ : Nonempty B.X := ⟨B.ops.unit⟩
  let T := basis B.ops (B.edgeIndices u) (B.checkIndices w) B.label P
  let L := Nat.clog 2 (T.size+2)
  have hm : 2^256 ≤ T.size := v.wide.trans (basis_lower B u w P ha)
  have hs := gapIndex_spec T.size L hm rfl
  have hz : 2^(gapIndex L+1) < T.size :=
    (Nat.le_mul_of_pos_left _ (by have := hs.1; positivity : 0 < 16*L^2)).trans_lt hs.2.2.2
  exact compile_directory B.ops (B.edgeIndices u) T v.legal (v.extendLaw u w P)
    rows B.order (gapIndex L) hz v.call hs.2.1 hv

theorem Recipe.assemble_directory (t : ℕ) (ht : 256 ≤ t) (R : Recipe A) (ok : R.Sound) :
    (R.assemble rows t ht ok).issued.Directory := by
  induction R with
  | base order g one =>
    rw [assemble]
    exact True.intro
  | next prior k j m u w P ih =>
    rw [assemble]
    rw [Sound] at ok
    let prev := prior.assemble rows t ht ok.1
    exact Instructions.extend_directory rows (prev.issued.pair k 95) u w P ok.2 (ih ok.1)

theorem Recipe.layers_directory (t : ℕ) (ht : 256 ≤ t) (R : Recipe A) (ok : R.Sound)
    (hh : 0 < R.height) :
    let B := R.assemble rows t ht ok
    ∀ ts y, B.layers ts = some y →
      visits y ≤ directoryRate R.height (Nat.log 2 B.level.n)*
        (1+Fintype.card I*B.level.n+slots y) := by
  intro B
  let _ := B.issued.finite
  have hv : B.issued.call.Directory R.height := R.assemble_directory rows t ht ok
  obtain ⟨run,he⟩ := B.active hh
  rw [he] at hv
  have hn : Fintype.card B.level.X = B.level.n :=
    (Fintype.card_congr B.level.order.symm).trans (Fintype.card_fin _)
  unfold Bundle.layers
  rw [he,← hn,← Fintype.card_prod]
  exact hv

end QLDPCEncoding.AddressLevel
