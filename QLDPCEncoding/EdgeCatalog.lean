import QLDPCEncoding.BinaryRead
import QLDPCEncoding.GroupEnumeration

namespace QLDPCEncoding.AddressLevel.GroupEnumeration
open OrderedTranslationTerms BinaryAddress TailEvaluation
variable {I : Type} {B : AddressLevel I} {h a : ℕ} (G : GroupEnumeration B h)
    (u : Fin a ≃ I)

def edgeCatalog (w : ℕ) : Counted (List (I × B.X)) :=
  ⟨enumerate u ×ˢ G.scan.value,G.scan.work+a*B.n*(2*w+2)⟩

theorem edgeCatalog_spec (w : ℕ) (hw : B.n ≤ 2^w) :
    (G.edgeCatalog u w).value = enumerate (B.edgeIndices u) ∧
    (G.edgeCatalog u w).work ≤ scanCost h w B.n + a*B.n*(2*w+2) := by
  unfold edgeCatalog
  dsimp only
  rw [G.scan_eq]
  exact ⟨(enumerate_prod u B.order).symm,Nat.add_le_add_right (G.scan_le w hw) _⟩

def edgeRead (w : ℕ) (i : Fin (a*B.n)) :=
  let t := readAt w (digits w i.val) (G.edgeCatalog u w).value
  (⟨t.value,t.work+a*B.n*(2*w)⟩ : Counted _)

theorem edgeRead_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (i : Fin (a*B.n)) :
    let t := G.edgeRead u w i
    t.value = some (B.edgeIndices u i) ∧ t.work ≤ readBudget (a*B.n) w (2*w) := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt i.isLt)
  rw [edgeRead,(G.edgeCatalog_spec u w ((Nat.le_mul_of_pos_left _ ha).trans hw)).1]
  have ht := readAt_spec w (enumerate (B.edgeIndices u)) i.val
    (by simp [enumerate]) (by simpa [enumerate] using hw)
  simp only [enumerate,List.length_map,List.length_finRange,List.getElem_map,
    List.getElem_finRange,Fin.eta] at ht
  exact ⟨ht.1,Nat.add_le_add_right ht.2 _⟩

def edgeKey (w : ℕ) (i : I) (x : B.X) : Counted (List Bool) := do
  let low ← G.read w x
  let high ← (⟨digits w (u.symm i).val,w⟩ : Counted _)
  let stride ← (⟨digits w B.n,w⟩ : Counted _)
  combine w stride high low

def keyBudget (h w : ℕ) := digitBudget h w + (w+(w+10*(w+1)^2))

theorem edgeKey_spec (w : ℕ) (hw : a*B.n ≤ 2^w) (i : I) (x : B.X) :
    let t := G.edgeKey u w i x
    t.value = digits w ((B.edgeIndices u).symm (i,x)).val ∧ t.work ≤ keyBudget h w := by
  have ha : 0 < a := Nat.zero_lt_of_lt (u.symm i).isLt
  obtain ⟨he,hb⟩ := G.spec w ((Nat.le_mul_of_pos_left _ ha).trans hw) x
  obtain ⟨hv,hc⟩ := combine_spec (u.symm i) (B.order.symm x) w hw
  simp only [edgeKey,Counted.bind_value,Counted.bind_work,he]
  exact ⟨hv,Nat.add_le_add hb (Nat.add_le_add_left (Nat.add_le_add_left hc _) _)⟩

end QLDPCEncoding.AddressLevel.GroupEnumeration
