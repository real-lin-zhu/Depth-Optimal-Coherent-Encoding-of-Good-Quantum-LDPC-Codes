import QLDPCEncoding.RankInputs

namespace QLDPCEncoding.InverseListing
open TailEvaluation AdditiveFFT

variable {r n m : ℕ} {I G J : Type} [Group G] [DecidableEq G] [DecidableEq I]
    [Fintype J] (jo : Fin (Fintype.card J) ≃ J) (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (a : Arithmetic G) (place : J → Finset (Fin m) → Counted (I × G))
    (ts : List (TranslationTerm I I G)) (q w : ℕ)

def gatheredColumns :=
  let data := measuredColumns a order rows ts m (periods r q)
  let keys := requests jo order rows a place
  gatherBits w data.value (fun i : Fin (Fintype.card J*Fintype.card J*2^Fintype.card (Fin m)) => keys.value[i])

theorem gatheredColumns_spec {x : J → J → Bits (Finset (Fin m))}
    (he : (numericConstants jo order rows a place ts q w).value = some x) :
    ∃ v, (gatheredColumns jo order rows a place ts q w).value = some v ∧
      (InverseListing.numericTransform jo v).value = x := by
  unfold numericConstants at he
  dsimp only [Counted.bind_value] at he
  unfold gatheredColumns
  dsimp only
  generalize hv : (gatherBits w _ _).value = z at he ⊢
  cases z with
  | none => contradiction
  | some v => exact ⟨v,rfl,Option.some.inj he⟩

end QLDPCEncoding.InverseListing

namespace QLDPCEncoding.FastLine.NumericRows
open TailEvaluation AdditiveFFT InverseListing

def headerWork (m a : ℕ) :=
  let d := a*(m+1)
  (1+a+a*a)+(1+d+d*d)

variable {J : Type} [Fintype J] {m : ℕ} (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset (Fin m)))

/-- Both tails use one rank pool built from the gathered coefficient columns. -/
inductive PoolTrace : ℕ → Prop
  | prepare {I G : Type} [Group G] [DecidableEq G] [DecidableEq I]
      {n r : ℕ} (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
      (a : Arithmetic G) (place : J → Finset (Fin m) → Counted (I × G))
      (ts : List (TranslationTerm I I G)) (q w : ℕ)
      (v : Vector Bit (Fintype.card J*Fintype.card J*2^Fintype.card (Fin m)))
      (hg : (gatheredColumns jo order rows a place ts q w).value = some v)
      (hx : (InverseListing.numericTransform jo v).value = x)
      (hi : (inputPool jo m (headers (numericTables v).value)).value = inputValues jo x)
      (hp : (rankPool (cardOrder (Equiv.refl _)) jo x).value =
        rankData (cardOrder (Equiv.refl _)) x) :
      PoolTrace ((numericConstants jo order rows a place ts q w).work +
        (rankPool (cardOrder (Equiv.refl _)) jo x).work +
        (inputPool jo m (headers (numericTables v).value)).work + headerWork m (Fintype.card J))

def PoolBudget (base : ℕ) :=
  ∃ z, PoolTrace jo x z ∧ z ≤ base + inputAllowance m (Fintype.card J) + headerWork m (Fintype.card J)

theorem poolBudget_spec {I G : Type} [Group G] [DecidableEq G] [DecidableEq I]
    {n r : ℕ} (order : Fin n ≃ I × G) (rows : Fin r ≃ I)
    (a : Arithmetic G) (place : J → Finset (Fin m) → Counted (I × G))
    (ts : List (TranslationTerm I I G)) (q w : ℕ)
    (he : (numericConstants jo order rows a place ts q w).value = some x) :
    PoolBudget jo x ((numericConstants jo order rows a place ts q w).work +
      (rankPool (cardOrder (Equiv.refl _)) jo x).work) := by
  obtain ⟨v,hg,hx⟩ := gatheredColumns_spec jo order rows a place ts q w he
  obtain ⟨hi,hc⟩ := inputPool_spec jo v
  rw [hx] at hi
  exact ⟨_,.prepare order rows a place ts q w v hg hx hi (rankPool_spec _ _ _).1,
    Nat.add_le_add_right (Nat.add_le_add_left hc _) _⟩

end QLDPCEncoding.FastLine.NumericRows
