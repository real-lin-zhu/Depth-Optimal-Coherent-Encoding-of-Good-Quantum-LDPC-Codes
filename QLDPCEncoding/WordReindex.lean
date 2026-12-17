import QLDPCEncoding.BranchArithmetic
import QLDPCEncoding.LayoutBudget

namespace QLDPCEncoding.FastLine.NumericRows
open BinaryAddress TailEvaluation

variable {X Y : Type} {n : ℕ} (o : Fin n ≃ X) (p : Fin n ≃ Y) (e : X ≃ Y)

/-- The supplied permutation acts on a single port bank. Only the first two
zones use it. The third zone carries the scratch names through unchanged. -/
def permutePort (w n : ℕ) (perm : List Bool → Counted (List Bool)) (x : List Bool) :
    Counted (List Bool) :=
  let a := subtractBits x (digits w n) false
  let b := subtractBits x (digits w (2*n)) false
  let r := if a.value.1 then perm x else if b.value.1 then do
      let i ← perm a.value.2
      BinaryAddress.plus (digits w n) i false
    else pure x
  ⟨r.value,a.work+b.work+r.work+4*w+2⟩

def PortMap (w price : ℕ) (perm : List Bool → Counted (List Bool)) :=
  ∀ i : Fin n, (perm (digits w i.val)).value = digits w (p.symm (e (o i))).val ∧
    (perm (digits w i.val)).work ≤ price

variable {w price : ℕ} {perm : List Bool → Counted (List Bool)}

theorem permutePort_spec (h : PortMap o p e w price perm) (hn : 2*n < 2^w) :
    Realizes w (price+34*(w+1)) (convert o p e) (permutePort w n perm) := by
  intro i hi
  obtain ⟨ha,hd,hc⟩ := zone_spec w i n hi (by omega)
  obtain ⟨hb,_,ht⟩ := zone_spec w i (2*n) hi hn
  simp only [permutePort,convert,ha,hb,hc,ht,decide_eq_true_eq]
  by_cases hx : i < n
  · obtain ⟨he,hw⟩ := h ⟨i,hx⟩
    simp only [if_pos hx,dif_pos hx]
    exact ⟨he,by dsimp at hw; omega⟩
  simp only [if_neg hx,dif_neg hx]
  by_cases hy : i < 2*n
  · let k : Fin n := ⟨i-n,by omega⟩
    obtain ⟨he,hw⟩ := h k
    obtain ⟨hu,hv⟩ := BinaryAddress.plus_spec w n (p.symm (e (o k))).val false
    dsimp [k] at he hw hu hv
    simp only [if_pos hy,dif_pos hy,Counted.bind_value,Counted.bind_work,
      hd (by omega),he,hu,hv,Bool.toNat_false,add_zero,true_and]
    omega
  · simp only [if_neg hy,dif_neg hy,Counted.pure_work,Counted.pure_value,true_and]
    omega

theorem reindex_price (hw : 2 ≤ w)
    (h : PortMap o p e (w+1) (price+36*(1+(w+1))^2) perm)
    (x : NumericRows) (hx : WellFormed n x) (hs : extent n x ≤ 2^w) :
    let t := writePairs (w+1) (permutePort (w+1) n perm) x.layers
    t.value = words (w+1) (reindex o p e x).layers ∧
    t.work ≤ (emit (reindex o p e x)).work * recordPrice w +
      price*(2*(reindex o p e x).layers.flatten.length) := by
  have hh : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn : 2*n < 2^(w+1) := lt_of_le_of_lt ((Nat.le_add_right _ _).trans hs) hh
  obtain ⟨ha,hb⟩ := (permutePort_spec o p e h hn).rows x.layers
    (InRange.mono hx (hs.trans hh.le))
  refine ⟨ha,hb.trans ?_⟩
  simp only [emit,one_mul,volume_reindex,reindex,rename,← List.map_flatten,List.length_map,
    volume,cells,recordPrice]
  have hp : 68*(w+1+1) ≤ 18*(1+(w+1))^2 := by nlinarith
  have hc := Nat.mul_le_mul_left x.layers.flatten.length hp
  ring_nf at hc ⊢
  omega

end QLDPCEncoding.FastLine.NumericRows
