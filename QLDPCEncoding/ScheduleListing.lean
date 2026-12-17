import QLDPCEncoding.PhysicalListing
import QLDPCEncoding.OrderedNativeChecks

namespace QLDPCEncoding.BitListing
variable {W : Type} {n : ℕ}

/-- The two incidence tables use the prescribed check order. The last
two streams give the initialization sites and the ordered CNOT layers. -/
abbrev Records (W : Type) :=
  (List (List W) × List (List W)) × (List W × List (List (CNOT W)))

def serialize (address : W ≃ Fin n) (x : Records W) : Counted (List Bool) :=
  let a := wire address
  concatWithWork (concatWithWork (layered a x.1.1) (layered a x.1.2))
    (concatWithWork (listWithWork a x.2.1) (layered (gate address) x.2.2))

theorem faithful (address : W ≃ Fin n) :
    Function.Injective (fun x : Records W => (serialize address x).value) := by
  apply IsPrefixCode.injective
  simp only [serialize,concatWithWork_value,listWithWork_value]
  exact prefixCode_pair
    (prefixCode_pair (layered_code _ (wire_code address)) (layered_code _ (wire_code address)))
    (prefixCode_pair (prefixCode_list (wire_code address)) (layered_code _ (gate_code address)))

theorem copyWork (address : W ≃ Fin n) (x : Records W) :
    (serialize address x).work ≤ 128*((serialize address x).value.length+1) := by
  have hw (u : W) : (wire address u).work ≤ 1*((wire address u).value.length+1) := by
    rw [wire_width,one_mul]
    exact Nat.le_succ _
  have hg (g : CNOT W) : (gate address g).work ≤ 10*((gate address g).value.length+1) :=
    concatWithWork_work_le _ _ 1 (hw _) (hw _)
  have hrs (ls : List (List W)) :
      (layered (wire address) ls).work ≤ 26*((layered (wire address) ls).value.length+1) := by
    have hh := listWithWork_work_le (listWithWork (wire address)) ls 9
      (fun row _ => (listWithWork_work_le _ row 1 (fun i _ => hw i)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    unfold layered
    omega
  have ht := listWithWork_work_le (listWithWork (gate address)) x.2.2 18
    (fun row _ => (listWithWork_work_le _ row 10 (fun i _ => hg i)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have hh := listWithWork_work_le _ x.2.1 1 (fun i _ => hw i)
  exact concatWithWork_work_le _ _ 60 (concatWithWork_work_le _ _ 26 (hrs _) (hrs _))
    (concatWithWork_work_le _ _ 26 (by omega) (by unfold layered; omega))

theorem bitLength (address : W ≃ Fin n) (x : Records W) :
    let b := Nat.clog 2 n
    (serialize address x).value.length =
      (1+2*x.1.1.length+x.1.1.flatten.length*(1+b)) +
      (1+2*x.1.2.length+x.1.2.flatten.length*(1+b)) +
      ((1+x.2.1.length*(1+b))+(1+2*x.2.2.length+x.2.2.flatten.length*(1+2*b))) := by
  intro b
  have hg (g : CNOT W) : (gate address g).value.length = 2*b := by
    simp [gate,wire_width,b,two_mul]
  simp only [serialize,concatWithWork_value,layered,listWithWork_value,List.length_append]
  rw [length_lists _ _ (wire_width address),length_lists _ _ (wire_width address),
    length_lists _ _ hg,length_list]
  simp only [wire_width,List.map_const',List.sum_replicate_nat,b]

/-- Total serialization work after enumerating the check incidences and
the encoder. The depth charge includes even empty CNOT layers. -/
theorem outputWorkRows (m : ℕ) (address : W ≃ Fin n) (x : Records W) (Δ gates depth : ℕ)
    (checks : x.1.1.length + x.1.2.length ≤ m)
    (hx : x.1.1.flatten.length ≤ x.1.1.length*Δ^2)
    (hz : x.1.2.flatten.length ≤ x.1.2.length*Δ^2)
    (hg : x.2.1.length + x.2.2.flatten.length ≤ gates)
    (hd : 1+x.2.2.length ≤ depth) :
    (serialize address x).work ≤
      128*((5 + 2*m + 2*depth) + (m*Δ^2 + 2*gates)*(1+Nat.clog 2 n)) := by
  apply (copyWork address x).trans
  apply Nat.mul_le_mul_left
  rw [bitLength]
  let b := Nat.clog 2 n
  have hi : x.1.1.flatten.length + x.1.2.flatten.length ≤ m*Δ^2 := by
    apply (Nat.add_le_add hx hz).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right (Δ^2) checks
  have hj : x.1.1.flatten.length + x.1.2.flatten.length +
      x.2.1.length + 2*x.2.2.flatten.length ≤ m*Δ^2 + 2*gates := by omega
  have ht := Nat.mul_le_mul_right (1+b) hj
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2] at ht
  have hp : x.2.2.flatten.length*(1+2*b) ≤ 2*(x.2.2.flatten.length*(1+b)) := by
    rw [Nat.mul_left_comm 2]; gcongr <;> omega
  unfold b at ht hp
  omega

theorem outputWork (address : W ≃ Fin n) (x : Records W) (Δ gates depth : ℕ)
    (checks : x.1.1.length + x.1.2.length ≤ n)
    (hx : x.1.1.flatten.length ≤ x.1.1.length*Δ^2)
    (hz : x.1.2.flatten.length ≤ x.1.2.length*Δ^2)
    (hg : x.2.1.length + x.2.2.flatten.length ≤ gates)
    (hd : 1+x.2.2.length ≤ depth) :
    (serialize address x).work ≤
      128*((5 + 2*n + 2*depth) + (n*Δ^2 + 2*gates)*(1+Nat.clog 2 n)) := by
  exact outputWorkRows n address x Δ gates depth checks hx hz hg hd

end QLDPCEncoding.BitListing

namespace QLDPCEncoding.OrderedNativeChecks

variable {A B X C D : Type} {a b m : ℕ}

theorem incidenceCount (mul : X → X → X) (genL : A → X) (genR : B → X)
    (flipL : A → A) (flipR : B → B) (as : Fin a ≃ A) (bs : Fin b ≃ B)
    (order : Fin m ≃ Bool × Face C D X) (corner : Bool → Bool × Bool)
    (u : C → Bits A) (v : D → Bits B) :
    let rows := (emitRows mul genL genR flipL flipR as bs order corner u v).map Prod.snd
    rows.length = m ∧ rows.flatten.length ≤ m*(a*b) := by
  intro rows
  have he : rows.length = m := by unfold rows; rw [List.length_map,length_emitRows]
  refine ⟨he,?_⟩
  have hr : ∀ w ∈ rows, w.length ≤ a*b := by
    intro w hw
    obtain ⟨⟨i,s⟩,hi,rfl⟩ := List.mem_map.mp hw
    have hh := (mem_emitRows mul genL genR flipL flipR as bs order corner u v i s).mp hi
    subst s
    unfold rowSupport
    apply (NativeCheckEmission.length_support_le _ _ _ _ _ _ _ _ _ _ _ _).trans
    simp [OrderedTranslationTerms.enumerate]
  rw [← he]
  clear he
  clear_value rows
  induction rows with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))) (hr w (by simp))

end QLDPCEncoding.OrderedNativeChecks
