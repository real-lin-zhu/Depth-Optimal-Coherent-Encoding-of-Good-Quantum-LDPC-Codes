import QLDPCEncoding.OrderedReadout
import QLDPCEncoding.LineUpdate

namespace QLDPCEncoding.SparseReadout
variable {I J B W P : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
  [DecidableEq B] [DecidableEq P] [Fintype B] [Fintype I] [Fintype J] [Fintype W]

def scheduleLayers (lines : Fin (Fintype.card B) ≃ B)
    (left : Fin (Fintype.card I) ≃ I) (right : Fin (Fintype.card J) ≃ J)
    (work : Fin (Fintype.card W) ≃ W) (e : B × (I ⊕ J) ≃ P)
    (fit : 2 * Fintype.card J + Fintype.card W ≤
      (Fintype.card B - 1) * (Fintype.card I + Fintype.card J))
    (A : List (List (CNOT (Wire I J W)))) :=
  (AdditiveFFT.sites lines).flatMap fun b =>
    CNOT.embedLayers (linePlace lines left right work fit e b) A

theorem scheduleLayers_spec (lines : Fin (Fintype.card B) ≃ B)
    (left : Fin (Fintype.card I) ≃ I) (right : Fin (Fintype.card J) ≃ J)
    (work : Fin (Fintype.card W) ≃ W) (e : B × (I ⊕ J) ≃ P)
    (fit : 2 * Fintype.card J + Fintype.card W ≤
      (Fintype.card B - 1) * (Fintype.card I + Fintype.card J))
    (A : List (List (CNOT (Wire I J W)))) (hv : CNOT.ValidLayers A)
    (V : Bits I →ₗ[Bit] Bits J) (M : Bits J ≃ₗ[Bit] Bits J)
    (hrun : ∀ x y w, CNOT.run A.flatten (additionWord x y w) =
      additionWord x (y + M.symm (V x)) w)
    (T : Module.End Bit (Bits P))
    (spec : ∀ x b u, T x (e (b,u)) = updatedLine V M (fun v => x (e (b,v))) u) :
    let L := scheduleLayers lines left right work e fit A
    CNOT.ValidLayers L ∧ CNOT.linearRun L.flatten = T ∧
      L.flatten.length = Fintype.card B * A.flatten.length ∧
      L.length = Fintype.card B * A.length := by
  let f := borrow lines left right work fit
  let step (b : B) := CNOT.embedLayers (address e b (f b)) A
  have one (b : B) (x : Bits P) (a : B) (u : I ⊕ J) :
      CNOT.run (step b).flatten x (e (a,u)) =
        if a = b then T x (e (a,u)) else x (e (a,u)) := by
    let p := address e b (f b)
    let z := x ∘ p
    have hz : z = additionWord (z ∘ Sum.inl) (fun j => z (.inr (.inl j)))
        (fun w => z (.inr (.inr w))) := by funext t; rcases t with i|j|w <;> rfl
    have hr := CNOT.run_embed p A.flatten x
    change _ = CNOT.run A.flatten z at hr
    rw [hz,hrun] at hr
    unfold step
    rw [CNOT.flatten_embedLayers]
    split
    · subst a
      rw [spec]
      cases u with
      | inl i => exact congrFun hr (.inl i)
      | inr j => exact congrFun hr (.inr (.inl j))
    · rename_i h
      by_cases hm : e (a,u) ∈ Set.range p
      · obtain ⟨i,hi⟩ := hm
        rcases i with i|j|w
        · exact (h (congrArg Prod.fst (e.injective hi.symm))).elim
        · exact (h (congrArg Prod.fst (e.injective hi.symm))).elim
        · rw [← hi]
          exact congrFun hr (.inr (.inr w))
      · exact CNOT.run_embed_off p _ _ _ hm
  have many (l : List B) (hl : l.Nodup) (x : Bits P) (a : B) (u : I ⊕ J) :
      CNOT.run (l.flatMap step).flatten x (e (a,u)) =
        if a ∈ l then T x (e (a,u)) else x (e (a,u)) := by
    induction l generalizing x with
    | nil => simp [CNOT.run]
    | cons b l ih =>
      rw [List.flatMap_cons,List.flatten_append,CNOT.run_append,ih (List.nodup_cons.mp hl).2]
      by_cases ha : a ∈ l
      · have hn : a ≠ b := by rintro rfl; exact (List.nodup_cons.mp hl).1 ha
        simp only [List.mem_cons,ha,or_true,ite_true,spec,one,if_neg hn]
      · simp only [List.mem_cons,ha,or_false,ite_false,one]
  let l := AdditiveFFT.sites lines
  obtain ⟨hn,ha⟩ := AdditiveFFT.sites_spec lines
  change CNOT.ValidLayers (l.flatMap step) ∧ CNOT.linearRun (l.flatMap step).flatten = T ∧
    (l.flatMap step).flatten.length = _ ∧ (l.flatMap step).length = _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro layer h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
    exact CNOT.embedLayers_valid _ hv _ hb
  · apply LinearMap.ext
    intro x
    rw [CNOT.linearRun_apply]
    funext t
    obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective t
    rw [many l hn x a u,if_pos (show a ∈ l from ha a)]
  · have count (s : List B) : (s.flatMap step).flatten.length = s.length * A.flatten.length := by
      induction s with
      | nil => simp
      | cons b s ih =>
        rw [List.flatMap_cons,List.flatten_append,List.length_append,ih]
        simp only [step,List.length_cons,Nat.succ_mul,add_comm,CNOT.embedLayers_gateCount]
    rw [count]
    simp [l,AdditiveFFT.sites]
  · have count (s : List B) : (s.flatMap step).length = s.length * A.length := by
      induction s with
      | nil => simp
      | cons b s ih =>
        rw [List.flatMap_cons,List.length_append,ih]
        simp only [step,List.length_cons,Nat.succ_mul,add_comm,CNOT.embedLayers_depth]
    rw [count]
    simp [l,AdditiveFFT.sites]

end QLDPCEncoding.SparseReadout
