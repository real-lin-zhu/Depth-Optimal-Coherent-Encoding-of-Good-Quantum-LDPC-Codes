import QLDPCEncoding.ListedFFT

namespace QLDPCEncoding.AdditiveFFT.BinaryField
noncomputable section
open ButterflyCircuit

variable {s : ℕ} [NeZero s] [Fact (Irreducible (candidate (modulus s)))]
  {B : Type} [Fintype B] [DecidableEq B]

local notation "φ" => powerCoordinates s

set_option maxHeartbeats 1200000 in
theorem fft_spec (hs : 0 < s) (l : List (Coordinates s)) (good : Good (fieldList l))
    (bs : List B) (hb : bs.Nodup) (ha : ∀ i, i ∈ bs) (a : B → Coordinates s) :
    let L := fftLayers (modulus s) hs l bs a
    CNOT.ValidLayers L ∧ L.length = l.length*(s+1) ∧
    L.flatten.length ≤ l.length*(s+1)*(Fintype.card B * 2^l.length * s) ∧
    ∀ f : B → Path (fieldList l) → Extension s,
      CNOT.run L.flatten (encode φ _ f) =
        encode φ _ (fun d => transform (fieldList l) ((φ).symm (a d)) (f d)) := by
  induction l generalizing B with
  | nil =>
    intro L
    refine ⟨?_,by simp [L,fftLayers],by simp [L,fftLayers],fun f => rfl⟩
    intro _ h; simp [L,fftLayers] at h
  | cons b l ih =>
    let y := (φ).symm b
    let z := fieldList l
    let t := fun d => (φ).symm (a d)
    let a' := fun p : B × Bool => freeze (a p.1 + if p.2 then b else 0)
    have hn := hb.product (by decide : [false,true].Nodup)
    obtain ⟨hv,hd,hg,hr⟩ := ih good.2 _ hn (fun p =>
      List.mem_product.mpr ⟨ha _,by cases p.2 <;> simp⟩) a'
    let M := fun p : B × Path z => matrix φ (factor z y (t p.1))
    let A := orderedLayers (bs ×ˢ paths l) (List.finRange s) M
    let R := fftLayers (modulus s) hs l (bs ×ˢ [false,true]) a'
    let T := CNOT.embedLayers (top y z).toEmbedding A
    have he : fftLayers (modulus s) hs (b::l) bs a =
        T ++ CNOT.embedLayers (child y z).toEmbedding R := by
      rw [fftLayers]
      simp only [factor_matrix hs l b _ good.1]
      rfl
    obtain ⟨hp,hq⟩ := paths_spec l
    obtain ⟨ht,dt,gt,run⟩ := ordered_spec _ _ M (hb.product hp) (List.nodup_finRange s)
      (fun p => List.mem_product.mpr ⟨ha _,hq _⟩) (fun _ => List.mem_finRange _)
    rw [Fintype.card_fin] at dt gt
    rw [he]
    refine ⟨?_,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact CNOT.embedLayers_valid _ ht _ h
      · exact CNOT.embedLayers_valid _ hv _ h
    · unfold T A R
      rw [List.length_append,CNOT.embedLayers_depth,CNOT.embedLayers_depth,
        dt,hd,List.length_cons,Nat.succ_mul,add_comm]
    · unfold T A R
      rw [List.flatten_append,List.length_append,CNOT.embedLayers_gateCount,CNOT.embedLayers_gateCount]
      have hc : Fintype.card (Path z) = 2 ^ l.length := by
        rw [← Nat.card_eq_fintype_card,pathCard]; simp [z,fieldList]
      rw [Fintype.card_prod,hc] at gt
      rw [Fintype.card_prod,Fintype.card_bool] at hg
      refine (Nat.add_le_add gt hg).trans ?_
      rw [List.length_cons,pow_succ]
      nlinarith [Nat.zero_le ((s+1)*(Fintype.card B * 2^l.length * s))]
    · intro f
      have H : CNOT.run T.flatten (encode φ _ f) ∘ child y z =
          encode φ z (children y z t f) := by
        rw [← topRun]
        funext p
        obtain ⟨q,hq⟩ := (top (B := B) (I := Fin s) y z).surjective (child y z p)
        simp only [Function.comp_apply,← hq,T]
        exact (congrFun (CNOT.run_embedLayers_equiv (top y z) A (encode φ _ f)) q).trans
          ((congrFun (run _) q).trans
            (congrFun (CNOT.run_embedLayers_equiv (top y z) (circuit M) (encode φ _ f)) q).symm)
      rw [List.flatten_append,CNOT.run_append]
      funext p
      obtain ⟨q,rfl⟩ := (child (B := B) (I := Fin s) y z).surjective p
      have h := CNOT.run_embedLayers_equiv (child y z) R (CNOT.run T.flatten (encode φ _ f))
      rw [H] at h
      unfold R at h
      rw [hr] at h
      have hx (p : B × Bool) : (φ).symm (a' p) = t p.1 + if p.2 then y else 0 := by
        cases hp : p.2 <;> simp [a',t,y,hp]
      simp only [hx] at h
      exact congrFun h q

end
end QLDPCEncoding.AdditiveFFT.BinaryField
