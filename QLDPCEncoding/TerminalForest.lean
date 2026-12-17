import QLDPCEncoding.TerminalWork
import QLDPCEncoding.ForestBatchWork
import QLDPCEncoding.PackingWork

namespace QLDPCEncoding.AdditiveFFT.EvalTree
open Finset
noncomputable section
variable {m L B q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]

theorem gateCountBlock {X W : Type} {rows : List (List (X × X))} {n : ℕ}
    {ls : List (List (CNOT W))} (h : LayerBlock rows n ls) :
    rows.flatten.length ≤ ls.flatten.length := by
  obtain ⟨U,f,e,L,a,b,_,rfl,rfl⟩ := h
  rw [← List.map_flatten,List.length_map,List.flatten_append,List.flatten_append,
    List.length_append,List.length_append,CNOT.embedLayers_gateCount]
  omega

/-- Include numbering, generation and merging of the padded terminal layers. -/
theorem terminalWork_le (o : VisitOrder K) (s : Settings m L B q D) (r k : ℕ) (t : K → Task)
    (h : ∀ i, Ready m L B q r D (t i)) :
    let xs := (planIntervals m L B k q r (o.items.map (codeOf t))).terminal
    xs.length ≤ volume t ∧ (∀ x ∈ xs, x.dim ≤ m) ∧
    (emitTerminal m xs).value.flatten.length ≤ (2*m+1)*volume t ∧
    (emitTerminal m xs).work ≤
      2*m+2+volume t*(32*(m+2)^3) := by
  induction r generalizing K with
  | zero =>
    obtain ⟨P,_,g,_,_,_,block⟩ := last o (fun i => (h i).1) q
    refine ⟨?_,?_,(gateCountBlock block).trans g,emitTerminal_work o t m (fun i => (h i).1)⟩
    · rw [planIntervals]
      simp only [List.length_map,visitLength]
      calc
        _ = ∑ _i : K, 1 := by simp
        _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_two_pow
    · intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact (h i).1
  | succ r ih =>
    let a := fun i => Classical.choice (growTree s.hpow s.hd B (t i) (h i).1
      (h i).first.1 (h i).first.2)
    have hh := familyShrink a s h
    have he : (o.items.map (codeOf t)).flatMap
        (fun x => frontierScan m L B x.dim x.cap) =
        (nextOrder a o).items.map (codeOf (nextFamily a).task) := by
      rw [List.flatMap_map]
      exact (nextOrder_eq a o).symm
    rw [planIntervals,he]
    obtain ⟨hl,hd,hg,hw⟩ := ih (nextOrder a o) _ (familyReady a h)
    have hv : volume (nextFamily a).task ≤ volume t := by omega
    exact ⟨hl.trans hv,hd,hg.trans (Nat.mul_le_mul_left _ hv),
      hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _)⟩

/-- Combined local generation charge. This excludes the translation of
the nested wire names and the final physical schedule serialization. -/
theorem localGeneration (o : VisitOrder K) (s : Settings m L B q D) (hb : B*L^3 ≤ m) (k : ℕ)
    (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (t : K → Task) (h : ∀ i, Ready m L B q L D (t i)) (hq : volume t = q) :
    forestWork s L t h + (emitTerminal m (planIntervals m L B k q L (o.items.map (codeOf t))).terminal).work + packingWork s k L o t h ≤ 24*q*m^96 := by
  have hp := packingWork_le s k L o t h
  have ht := (terminalWork_le o s L k t h).2.2.2
  rw [hq] at hp ht
  have hz : 32*(m+2)^3 + 12 + 4*m ≤ m^96 := by
    have h₁ : m^8 ≤ m^96 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ := Nat.pow_le_pow_left hm 5
    have h₃ := Nat.pow_le_pow_left (show m+2 ≤ 2*m by omega) 3
    have h₄ : m ≤ m^3 := Nat.le_self_pow (by decide) m
    nlinarith only [hm,h₁,h₃,h₄,Nat.mul_le_mul_right (m^3) h₂]
  have hg := Nat.mul_le_mul_left q hz
  have hc : L ≤ q*m := s.hL.trans (Nat.le_mul_of_pos_left _ s.hq)
  have hqm := Nat.le_mul_of_pos_left m s.hq
  nlinarith only [hm,hqm,hg,hc,hp,ht,forestBatchBound s hb hm hl t h hq]

end
end QLDPCEncoding.AdditiveFFT.EvalTree
