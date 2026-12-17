import QLDPCEncoding.RankReads
import QLDPCEncoding.TailQuery

namespace QLDPCEncoding.FastLine
open TailEvaluation AdditiveFFT TailProjection

variable {J : Type} [Fintype J] [DecidableEq J] {m k : ℕ}
    (jo : Fin (Fintype.card J) ≃ J) (x : J → J → Bits (Finset (Fin m)))
    {E : Finset (Finset (Fin m))} (plan : TailPlan E k)

/-- Read the supported matrices in the same order as productFrom and highFrom. -/
def matrixRequests : Bool × List (Finset (Fin m)) :=
  let xs := supportOrder (Equiv.refl _) E
  match plan with
  | .low _ _ => (false,xs.items.map Subtype.val)
  | .high _ _ => (true,(dualOrder E xs).items.map Subtype.val)

def matrixStream :=
  let v := cardOrder (Equiv.refl (Fin m))
  let q := matrixRequests plan
  siteStream v jo (rankHeaders v jo x) q.1 q.2

def matrixValues :=
  let v := cardOrder (Equiv.refl (Fin m))
  let o := channelOrder jo (Fin m)
  let xs := supportOrder (Equiv.refl _) E
  match plan with
  | .low _ _ => xs.items.map fun s =>
      Vector.ofFn fun i => Vector.ofFn fun j => rankMatrix E v x s (o i) (o j)
  | .high _ _ => (dualOrder E xs).items.map fun s =>
      Vector.ofFn fun i => Vector.ofFn fun j =>
        rankMatrix (dual E) v (fun b a => x a b) s (o i) (o j)

def matrixAllowance (m a : ℕ) :=
  let d := a*(m+1)
  2^m*d*d*channelBudget m d

theorem matrixStream_spec :
    (matrixStream jo x plan).value = matrixValues jo x plan ∧
    (matrixStream jo x plan).work ≤ matrixAllowance m (Fintype.card J) := by
  let v := cardOrder (Equiv.refl (Fin m))
  let q := matrixRequests plan
  obtain ⟨he,hc⟩ := siteStream_spec v jo x q.1 q.2
  constructor
  · unfold matrixStream
    rw [he]
    unfold q
    cases plan <;> simp only [matrixRequests,matrixValues,List.map_map,Function.comp_def] <;> rfl
  · have hn : q.2.length ≤ 2^m := by
      have h (F : Finset (Finset (Fin m))) (u : VisitOrder F) : u.items.length ≤ 2^m := by
        rw [show u.items.length = Fintype.card F from (WireOrder.labels u).length,Fintype.card_coe]
        simpa using Finset.card_le_univ F
      unfold q
      cases plan <;> simp only [matrixRequests,List.length_map] <;> apply h
    apply hc.trans
    rw [channelCard,channels,Fintype.card_fin]
    unfold matrixAllowance
    dsimp only
    gcongr

end QLDPCEncoding.FastLine
