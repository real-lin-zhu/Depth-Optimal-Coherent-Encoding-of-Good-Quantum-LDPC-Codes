import QLDPCEncoding.FieldSearch
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra

namespace QLDPCEncoding.AdditiveFFT.BinaryField

variable {s u v b : ℕ} {U R : Type}

/-- The binary coordinate changes fastest, followed by the symbol
within a node. Unused slots form a suffix of the rectangular array. -/
def rowAddress (vars : Fin u ≃ U) (rows : Fin v ≃ R)
    (h : v ≤ u*(b*s)) : R ↪ U × Fin b × Fin s :=
  rows.symm.toEmbedding.trans ((Fin.castLEEmb h).trans
    (finProdFinEquiv.symm.trans (vars.prodCongr finProdFinEquiv.symm)).toEmbedding)

noncomputable section

abbrev Extension (s : ℕ) := AdjoinRoot (candidate (modulus s))

def powerCoordinates (s : ℕ) : Extension s ≃ₗ[Bit] Bits (Fin s) :=
  ((AdjoinRoot.powerBasisAux' (monic (modulus s))).reindex (finCongr (degree _))).equivFun

theorem card [Fintype (Extension s)] :
    Fintype.card (Extension s) = 2^s := by
  rw [Fintype.card_congr (powerCoordinates s).toEquiv]
  simp [Bits,Bit,ZMod.card]

end
end QLDPCEncoding.AdditiveFFT.BinaryField
