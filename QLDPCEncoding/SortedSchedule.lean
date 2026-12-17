import QLDPCEncoding.RecordOrder
import QLDPCEncoding.ScheduleListing

namespace QLDPCEncoding.BitListing
variable {W : Type} {n : ℕ}

def sortBudget (bits m : ℕ) :=
  m*((5*Nat.clog 2 m+3)*(bits+2+Nat.clog 2 m))

theorem sortBudget_mono {bits m k : ℕ} (hm : m ≤ k) :
    sortBudget bits m ≤ sortBudget bits k := by
  have hc : Nat.clog 2 m ≤ Nat.clog 2 k := Nat.clog_le_of_le_pow
    (hm.trans (Nat.le_pow_clog (by decide) k))
  unfold sortBudget
  gcongr

/-- Last pass of Appendix F. The three lists can arrive in any order
once expansion has assigned their record offsets. -/
def sortedOutput (address : W ≃ Fin n)
    (X Z : List (Option W × ℕ)) (H : List W)
    (G : List (Option (CNOT W) × ℕ)) : Counted (List Bool) := do
  let u ← recoverLayers (Nat.clog 2 n) X
  let v ← recoverLayers (Nat.clog 2 n) Z
  let L ← recoverLayers (2*Nat.clog 2 n) G
  serialize address ((u,v),(H,L))

theorem sortedOutput_spec (address : W ≃ Fin n) (x : Records W) (Δ gates depth : ℕ)
    (checks : x.1.1.length + x.1.2.length ≤ n)
    (hx : x.1.1.flatten.length ≤ x.1.1.length*Δ^2)
    (hz : x.1.2.flatten.length ≤ x.1.2.length*Δ^2)
    (hg : x.2.1.length + x.2.2.flatten.length ≤ gates)
    (hd : 1+x.2.2.length ≤ depth)
    {X Z : List (Option W × ℕ)} {G : List (Option (CNOT W) × ℕ)}
    (px : X.Perm (marked x.1.1).zipIdx) (pz : Z.Perm (marked x.1.2).zipIdx)
    (pg : G.Perm (marked x.2.2).zipIdx) :
    let y := sortedOutput address X Z x.2.1 G
    let b := Nat.clog 2 n
    y.value = (serialize address x).value ∧
    y.work ≤ sortBudget b (n+n*Δ^2) + (sortBudget b (n+n*Δ^2) +
      (sortBudget (2*b) (depth+gates) +
        128*((5 + 2*n + 2*depth) + (n*Δ^2 + 2*gates)*(1+b)))) := by
  intro y b
  obtain ⟨ex,wx⟩ := recoverLayers_spec b _ _ px
  obtain ⟨ez,wz⟩ := recoverLayers_spec b _ _ pz
  obtain ⟨eg,wg⟩ := recoverLayers_spec (2*b) _ _ pg
  have ix : x.1.1.length ≤ n := by omega
  have iz : x.1.2.length ≤ n := by omega
  unfold y sortedOutput
  dsimp only [Counted.bind_value,Counted.bind_work]
  unfold b at *
  rw [ex,ez,eg]
  refine ⟨rfl,Nat.add_le_add (wx.trans (sortBudget_mono ?_))
    (Nat.add_le_add (wz.trans (sortBudget_mono ?_))
      (Nat.add_le_add (wg.trans (sortBudget_mono ?_)) (outputWork address x Δ gates depth checks hx hz hg hd)))⟩
  · exact Nat.add_le_add ix (hx.trans (Nat.mul_le_mul_right _ ix))
  · exact Nat.add_le_add iz (hz.trans (Nat.mul_le_mul_right _ iz))
  · omega

end QLDPCEncoding.BitListing
