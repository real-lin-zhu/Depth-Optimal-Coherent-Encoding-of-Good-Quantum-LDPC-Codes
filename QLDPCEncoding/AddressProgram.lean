import QLDPCEncoding.AddressLevel
import QLDPCEncoding.CayleyFamily

namespace QLDPCEncoding.AddressLevel
open FreeSeed FreeSeed.Arithmetic ExpandingTowerLevel

/-- Fixed data for the address algorithm. No constructor takes a function
of the truncation level. The seed coefficients and every local matrix
are supplied once for the entire family. -/
inductive Recipe : Type → Type 1 where
  | base {I : Type} {r : ℕ} (order : Fin r ≃ I) (g : I → Fixed) (one : Fixed) :
      Recipe (Bool × I)
  | next {I C : Type} {a c : ℕ} (prior : Recipe I) (k j m : ℕ)
      (u : Fin a ≃ AmplifiedSeedLabel I k) (w : Fin c ≃ C)
      (P : Matrix C (AmplifiedSeedLabel I k) Bit) :
      Recipe (Bool × Fin (m+1) × WalkPowerLabel (Bool × Bool × AmplifiedSeedLabel I k) j)

namespace Recipe

def height {I : Type} : Recipe I → ℕ
  | .base .. => 0
  | .next p .. => p.height + 1

def initial {I : Type} (g : I → Fixed) (one : Fixed) (s : ℕ)
    (xs : List Record) (rows : List (List ℕ)) (hp : 0 < xs.length) : AddressLevel (Bool × I) :=
  let o := seedOps xs rows hp (record s one).value
  { X := Fin xs.length
    eqX := inferInstance
    n := xs.length
    order := Equiv.refl _
    ops := o
    label p := if p.1 then seedLabel xs hp s (g p.2) else o.unit }

end Recipe
end QLDPCEncoding.AddressLevel
