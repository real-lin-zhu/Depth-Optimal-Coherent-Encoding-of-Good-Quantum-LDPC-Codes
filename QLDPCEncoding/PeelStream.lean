import QLDPCEncoding.SmallScan
import QLDPCEncoding.RecordPrice
import QLDPCEncoding.CutoffScan

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open TailEvaluation FastLine FastLine.NumericRows

/-- Erasing one distinguished bit has at most two preimages. -/
theorem stage_lower {p : ℕ} (i : Fin p) :
    2^p ≤ 2*(numberedStage i).length := by
  let f : Finset (Fin p) → Bool × {s : Finset (Fin p) // i ∉ s} :=
    fun s => (decide (i ∈ s),⟨s.erase i,Finset.notMem_erase _ _⟩)
  have hin : Function.Injective f := by
    intro a b h
    have ha := congrArg Prod.fst h
    have he := congrArg (fun z => z.2.val) h
    simp only [f,decide_eq_decide] at ha he
    ext j
    by_cases hj : j = i
    · exact hj.symm ▸ ha
    · simpa [hj] using (show j ∈ a.erase i ↔ j ∈ b.erase i by rw [he])
  have hcard := Fintype.card_le_of_injective _ hin
  let l := selectMasks (fun s : Finset (Fin p) => i ∉ s)
  have hl : l.length = Fintype.card {s : Finset (Fin p) // i ∉ s} :=
    (WireOrder.labels (⟨l,(selected _).1,(selected _).2⟩ : VisitOrder _)).length
  simp only [Fintype.card_finset,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at hcard
  simp only [numberedStage,List.length_map]
  exact hcard.trans_eq (congrArg (2*·) hl.symm)

theorem transform_lower {p : ℕ} (h : 1 ≤ p) :
    2^p ≤ 2*(numberedTransform p).flatten.length := by
  let i : Fin p := ⟨0,h⟩
  have he : numberedStage i ∈ numberedTransform p := List.mem_map.mpr
    ⟨i,List.mem_reverse.mpr (List.mem_finRange _),rfl⟩
  obtain ⟨a,b,ha⟩ := List.append_of_mem he
  rw [ha,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
  have := stage_lower i
  omega

variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)

def peeled (w : ℕ) :=
  let z := scanTransform (Fintype.card P)
  let x := maskScan (Fintype.card U)
  let ls := CNOT.embedLayers po.finsetCongr.toEmbedding z.value
  let ys := CNOT.parallelOn (x.value.map vo.finsetCongr) ls
  (⟨ys,z.work+x.work+(ls.flatten.length+ys.flatten.length)*recordPrice w⟩ : Counted _)

omit [DecidableEq P] [DecidableEq U] in
theorem peeled_eq (w : ℕ) : (peeled po vo w).value = peeledRows po vo := by
  simp only [peeled,scanTransform_eq,maskScan_eq]
  rfl

theorem peeled_work {w : ℕ} (hp : 1 ≤ Fintype.card P)
    (ha : Fintype.card P ≤ w) (hb : Fintype.card U ≤ w) :
    (peeled po vo w).work ≤ 4*(peeledRows po vo).flatten.length * recordPrice w := by
  let g := (numberedTransform (Fintype.card P)).flatten.length
  let n := (peeledRows po vo).flatten.length
  have hn : n = 2^Fintype.card U * g := by
    simp only [n,peeledRows,prefixLayers,CNOT.parallelOn_gateCount,
      CNOT.embedLayers_gateCount,(subsets_spec vo).2.2,g]
  have h₁ : 2^Fintype.card P ≤ 2*g := transform_lower hp
  have hg : 1 ≤ g := by have : 1 ≤ 2^Fintype.card P := Nat.one_le_two_pow; omega
  have hu : 2^Fintype.card U ≤ n := hn.symm ▸ Nat.le_mul_of_pos_right _ hg
  have hx : g ≤ n := hn.symm ▸ Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have h₂ : (scanTransform (Fintype.card P)).work ≤ n*recordPrice w := by
    apply (scanTransform_work _).trans
    calc
      _ ≤ 2*n*(1+(w+1))^2*20 := by gcongr <;> omega
      _ ≤ _ := by unfold recordPrice; ring_nf; omega
  have h₃ : (maskScan (Fintype.card U)).work ≤ n*recordPrice w := by
    apply (Nat.le_add_right _ _).trans (le_trans (cutoffCost_le _) ?_)
    calc
      _ ≤ (2*n)*(12*(1+(w+1))^2) := Nat.mul_le_mul (show 1+2^Fintype.card U ≤ 2*n by have : 1 ≤ n := hg.trans hx; omega) (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ _ := by unfold recordPrice; ring_nf; omega
  have hv : (peeled po vo w).work =
      (scanTransform (Fintype.card P)).work+(maskScan (Fintype.card U)).work+
      (g+n)*recordPrice w := by
    change _ + _ + (_ + (peeled po vo w).value.flatten.length)*recordPrice w = _
    rw [peeled_eq]
    simp only [CNOT.embedLayers_gateCount,scanTransform_eq]
    rfl
  rw [hv]
  apply (Nat.add_le_add (Nat.add_le_add h₂ h₃)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hx n))).trans
  change _ ≤ 4*n*recordPrice w
  exact le_of_eq (by ring)

end QLDPCEncoding.AdditiveFFT.LayerStream
