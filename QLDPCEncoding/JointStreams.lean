import QLDPCEncoding.LogarithmicRows

namespace QLDPCEncoding.AddressLevel
open OrderedNativeChecks
variable {A : Type} {a r f b : ℕ} (R : Recipe A) (labels : Fin a ≃ A)
  (flip : A → A) (H J : Matrix (Fin r) A Bit) (u : Fin b → Bits A) (v : Fin f → Bits A)

def Recipe.joint (t : ℕ) : Option (Counted (List Bool × List Bool)) :=
  (R.build t).map fun Z =>
    let x := measuredStream Z labels flip
      (checkOrder (Equiv.refl _) (Equiv.refl _) Z.level.order) (fun h => (h,h)) H v
    let z := measuredStream Z labels flip
      (checkOrder (Equiv.refl _) (Equiv.refl _) Z.level.order) (fun h => (!h,h)) u J
    ⟨(x.value,z.value),Z.setup+x.work+z.work⟩

theorem Recipe.joint_spec (ha : 0 < a) (height : 0 < R.height) :
    ∃ C d : ℕ, ∀ t B, R.Bounded t B →
      let N := a*(a*B.n)
      ∃ out, R.joint labels flip H J u v t = some out ∧
        out.value = ((writeRows (xRecords B labels flip H v)).value,
          (writeRows (zRecords B labels flip J u)).value) ∧
        out.work ≤ C*N*(1+Nat.log 2 N)^d := by
  obtain ⟨c,d,h⟩ := R.logarithmicRows a ha height
  refine ⟨(2*r*f+2*b*r+2)*c,d,fun t B hb => ?_⟩
  obtain ⟨Z,e,rfl,hz⟩ := h t B hb
  let X := checkOrder (Equiv.refl (Fin r)) (Equiv.refl (Fin f)) Z.level.order
  let Y := checkOrder (Equiv.refl (Fin b)) (Equiv.refl (Fin r)) Z.level.order
  have hx := hz labels flip X (fun h => (h,h)) H v (.inl rfl)
  have hy := hz labels flip Y (fun h => (!h,h)) u J (.inr rfl)
  have he := (measuredStream_spec Z labels flip X (fun h => (h,h)) H v (.inl rfl)).1
  have hf := (measuredStream_spec Z labels flip Y (fun h => (!h,h)) u J (.inr rfl)).1
  rw [joint,e,Option.map_some]
  refine ⟨_,rfl,Prod.ext he hf,?_⟩
  let N := a*(a*Z.level.n)
  have hn : Z.level.n ≤ N :=
    (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ ha)
  have hn' : 1 ≤ N := (Nat.zero_lt_of_lt (Z.level.order.symm Z.level.ops.unit).isLt).trans_le hn
  have hrows : 2*(r*(f*Z.level.n))+1+(2*(b*(r*Z.level.n))+1) ≤ (2*r*f+2*b*r+2)*N := by
    nlinarith only [Nat.mul_le_mul_left (2*r*f+2*b*r) hn,hn']
  have htotal := Nat.add_le_add hx ((Nat.le_add_left _ _).trans hy)
  rw [← Nat.add_mul] at htotal
  refine htotal.trans ((Nat.mul_le_mul_right _ hrows).trans_eq ?_)
  unfold N
  ring

variable [Fintype A] [Nonempty A] {Y : ℕ → Type} [∀ t, Group (Y t)] [∀ t, Fintype (Y t)]
  (U : Module.Basis (Fin b) Bit H.mulVecLin.ker)
  (V : Module.Basis (Fin f) Bit J.mulVecLin.ker)
  (L : ∀ t, PairedLabels A (Y t)) {height : ℕ}

theorem Streamed.joint (hs : Streamed H J U V L height) (hh : 0 < height) :
    ∃ (T : Recipe A) (as : Fin (Fintype.card A) ≃ A) (rev : A → A) (C d : ℕ),
      ∀ t, let _ : DecidableEq (Y t) := Classical.decEq _
           let N := Fintype.card (Face A A (Y t))
           let u := fun i => (U i).val
           let v := fun i => (V i).val
           ∃ B out, T.run t = some B ∧ CheckListing B as rev H J (L t) U V ∧
             T.joint as rev H J u v t = some out ∧
             out.value = ((writeRows (xRecords B as rev H v)).value,
               (writeRows (zRecords B as rev J u)).value) ∧
             out.work ≤ C*N*(1+Nat.log 2 N)^d := by
  obtain ⟨T,as,rev,ht,_,h⟩ := hs
  obtain ⟨C,d,hc⟩ := T.joint_spec as rev H J (fun i => (U i).val)
    (fun i => (V i).val) Fintype.card_pos (by rwa [ht])
  refine ⟨T,as,rev,C,d,fun t => ?_⟩
  let _ : DecidableEq (Y t) := Classical.decEq _
  obtain ⟨B,hB,_,hchecks,hcost,_⟩ := h t
  obtain ⟨out,e,v,w⟩ := hc t B hcost
  refine ⟨B,out,hB,hchecks,e,v,?_⟩
  obtain ⟨wires,_⟩ := hchecks
  have hN := Fintype.card_congr wires
  rw [Fintype.card_fin] at hN
  rw [hN] at w
  exact w

end QLDPCEncoding.AddressLevel
