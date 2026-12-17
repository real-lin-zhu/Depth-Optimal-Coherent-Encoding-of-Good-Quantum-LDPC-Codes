import QLDPCEncoding.ClassEmission

namespace QLDPCEncoding.AdditiveFFT.ClassEmission
open FastLine TailEvaluation

def bill (u v d g : ℕ) := 100 * 2^u * (v+1) * (u+1)^2 + 8*(d+g)

theorem masks_le {U : Type} {u : ℕ} (e : Fin u ≃ U) (r v : ℕ) :
    (Suffix.scanActive e r).work + (maskScan u).work + 16*(2^u+1)*(v+1)*(u+1)^2 ≤
      100 * 2^u * (v+1) * (u+1)^2 := by
  have h : 1 ≤ 2^u := Nat.one_le_two_pow
  have h₁ : (maskScan u).work ≤ 2*2^u*(12*(u+1)^2) :=
    (Nat.le_add_right _ _).trans ((cutoffCost_le u).trans (Nat.mul_le_mul_right _ (by omega)))
  have h₂ : (Suffix.scanActive e r).work ≤ 2^u*(12*(u+1)^2) := by
    apply (Suffix.scanActive_work e r).trans
    apply (Nat.add_le_add_right h _).trans
    rw [Nat.add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  apply (Nat.add_le_add (Nat.add_le_add h₂ h₁)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
      (show 2^u+1 ≤ 2*2^u by omega))))).trans
  ring_nf
  omega

variable {U R T W : Type} [Fintype U] [Fintype R] [DecidableEq U]
    (ord : RowOrders U R)

theorem direct_work (r d g : ℕ) :
    (direct ord r).work ≤ bill (Fintype.card U) (Fintype.card R) d g := by
  simp only [direct,maskScan_eq,sites,List.length_map,List.length_finRange,
    show (masks (Fintype.card U)).length = 2^Fintype.card U by
      simpa only [subsets,List.length_map] using (subsets_spec ord.vars).2.2]
  exact (masks_le ord.vars r _).trans (Nat.le_add_right _ _)

theorem emit_work [Fintype T] (a : R → U) (src : GroupImage R T W) :
    (emit ord a src).work ≤ bill (Fintype.card U) (Fintype.card R)
      (rejoinRows ord a src).length (rejoinRows ord a src).flatten.length := by
  rw [← emit_eq]
  simp only [emit,maskScan_eq,sites,List.length_map,List.length_finRange,
    show (masks (Fintype.card U)).length = 2^Fintype.card U by
      simpa only [subsets,List.length_map] using (subsets_spec ord.vars).2.2]
  exact Nat.add_le_add_right ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans
    (masks_le ord.vars 0 _)) _

theorem bill_le {u v m L d g : ℕ} (hm : 4 ≤ m) (hu : u ≤ m) (hl : L ≤ m)
    (hv : v+1 ≤ m^22) (hd : d ≤ 2*(L*(L+1))+5)
    (hg : g ≤ (8*L*(L+1)+4)*(2^u*v)) :
    bill u v d g ≤ 2^u*(1000*m^88) := by
  have h₁ : 1 ≤ 2^u := Nat.one_le_two_pow
  have h₂ : 1 ≤ m^22 := Nat.one_le_pow _ _ (by omega)
  have h₃ : (u+1)^2 ≤ m^4 := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have h₄ : d ≤ 10*m^4 := by
    have : m^2 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have h₅ : 8*L*(L+1)+4 ≤ 20*m^4 := by
    have : m^2 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have h₆ : 10*m^4 ≤ 10*m^4*(2^u*m^22) := Nat.le_mul_of_pos_right _ (by positivity)
  apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) h₃)
    (Nat.mul_le_mul_left 8 (Nat.add_le_add (h₄.trans h₆)
      (hg.trans (Nat.mul_le_mul h₅ (Nat.mul_le_mul_left _ (show v ≤ m^22 by omega))))))).trans
  calc
    _ = 2^u*(340*m^26) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right (by omega) (by decide)))

end QLDPCEncoding.AdditiveFFT.ClassEmission
