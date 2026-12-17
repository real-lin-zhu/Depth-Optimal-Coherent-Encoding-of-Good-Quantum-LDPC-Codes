import QLDPCEncoding.ChildDescriptor

namespace QLDPCEncoding.AdditiveFFT

abbrev NodeKey (m p u k : ℕ) :=
  Σ i : Fin (min p k+1), Lane m u (p.choose i.val) (k-i.val)

def nodeCode {m p u k : ℕ} (j : NodeKey m p u k) : TaskCode := laneCode j.2

def nodeKeys (m p u k : ℕ) : List (NodeKey m p u k) :=
  (List.finRange (min p k+1)).flatMap fun i =>
    let v := p.choose i.val
    let left := (List.finRange (extraRows m u v (k-i.val))).map Sum.inl
    let right := (List.finRange v).map Sum.inr
    (left ++ right).map (Sigma.mk i)

noncomputable section
variable {m p u k L : ℕ} {D : ℝ}

def degreeCast (p k : ℕ) : Fin (min p k+1) ≃ Degree (Fin p) k :=
  finCongr (by rw [Fintype.card_fin])

theorem degreeCount (i : Fin (min p k+1)) :
    Fintype.card (DegreeRow (Fin p) k (degreeCast p k i)) = p.choose i.val := by
  rw [Fintype.card_finset_len]
  exact congrArg (fun n => n.choose i.val) (Fintype.card_fin _)

end
end QLDPCEncoding.AdditiveFFT
