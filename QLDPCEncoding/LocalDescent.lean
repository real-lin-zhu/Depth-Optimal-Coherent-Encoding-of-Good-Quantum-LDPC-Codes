import QLDPCEncoding.Algebra

/-! Accumulate the effects or readouts of the moves selected by the decoder. -/

namespace QLDPCEncoding.LocalDescent

variable {F Move : Type*}

def run (patch : Move → Bits F) (moves : List Move) (z : Bits F) : Bits F :=
  moves.foldl (fun word move => word + patch move) z

end QLDPCEncoding.LocalDescent
