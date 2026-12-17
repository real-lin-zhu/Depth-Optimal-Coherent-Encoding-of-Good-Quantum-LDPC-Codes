import QLDPCEncoding.SparseLayers

namespace QLDPCEncoding

variable {I J : Type*} [DecidableEq J]

def updatedLine (W : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J)
    (s : Bits (I ⊕ J)) : Bits (I ⊕ J) :=
  Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr + M.symm (W (s ∘ Sum.inl)))

end QLDPCEncoding
