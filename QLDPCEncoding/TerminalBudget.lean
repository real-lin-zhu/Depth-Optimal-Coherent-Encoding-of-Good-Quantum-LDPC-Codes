import QLDPCEncoding.DescriptorCount
import QLDPCEncoding.TerminalKeys
import QLDPCEncoding.TerminalForest
import QLDPCEncoding.DegreeTailEvaluation

namespace QLDPCEncoding.AdditiveFFT
open EvalTree
variable {m L B k : ℕ} {D : ℝ}

theorem numericRoots (s : Settings m L B (2^m) D) (hs : B*L^3 ≤ m)
    (hk : D = (m:ℝ)/2-k) (hb : D/(16*m)*B ≤ 2) :
    ∃ (o : VisitOrder (Fin (2^(3*L)))) (t : Fin (2^(3*L)) → Task),
      (∀ i, Ready m L B (2^m) L D (t i)) ∧ volume t = 2^m ∧
      o.items.map (codeOf t) = List.replicate (2^(3*L)) ⟨m-3*L,k,false⟩ := by
  have hl := s.hl
  have hp : 3*L ≤ m := by
    have h : 3 ≤ L^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (L^3) (positiveB s),Nat.mul_le_mul_right L h]
  let U := Fin (m-3*L)
  let a : Task := ⟨⟨U⟩,k,cardOrder (Equiv.refl U)⟩
  have ha : a.dim = m-3*L := Fintype.card_fin _
  have hv : 2^(3*L)*a.volume = 2^m := by rw [Task.volume,ha,← pow_add,Nat.add_sub_of_le hp]
  have hr := sliceReady s hs hk hb a (by omega) rfl hv
  let t := fun _ : Fin (2^(3*L)) => a
  let o : VisitOrder (Fin (2^(3*L))) :=
    ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
  have hvol : volume t = 2^m := by simp [volume,t,hv]
  have he : o.items.map (codeOf t) = List.replicate (2^(3*L)) ⟨m-3*L,k,false⟩ := by
    change (List.finRange _).map (fun _ => taskCode a false) = _
    rw [List.map_const',List.length_finRange]
    unfold taskCode
    rw [ha]
  exact ⟨o,t,fun _ => hr,hvol,he⟩

theorem numericTerminal (s : Settings m L B (2^m) D) (hs : B*L^3 ≤ m)
    (hk : D = (m:ℝ)/2-k) (hb : D/(16*m)*B ≤ 2) :
    let xs := (numericPlan m L B k).terminal
    let out := emitTerminal m xs
    (∀ p ∈ out.value.flatten,
      terminalKey p.1 < 2^(2*(m+1)) ∧ terminalKey p.2 < 2^(2*(m+1))) ∧
    out.value.flatten.length ≤ (2*m+1)*2^m ∧
    out.work ≤ 2*m+2+2^m*(32*(m+2)^3) := by
  obtain ⟨o,t,hr,hvol,he⟩ := numericRoots s hs hk hb
  have h := terminalWork_le o s L k t hr
  rw [he,hvol] at h
  exact ⟨fun _ hp => emittedKeys_lt h.1 h.2.1 hp,h.2.2⟩

def terminalOffset (m L k : ℕ) :=
  1+(2*(3*L)+1+L*(intervalRounds m k*(12*(10*L+1)+12)))

end QLDPCEncoding.AdditiveFFT
