import QLDPCEncoding.ChildPorts

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open Finset

abbrev FamilyIn {K : Type} (f : K → Task) := Σ i, (f i).In
abbrev FamilyOut {K : Type} (f : K → Task) := Σ i, (f i).Out

def familyValue {K : Type} (f : K → Task) :
    Bits (FamilyIn f) →ₗ[Bit] Bits (FamilyOut f) :=
  CleanAddition.blockMap fun i => (f i).value

def combineDepth (L : ℕ) := 2*(L*(L+1))+5 + 2*(10*L)
def combineSize (L : ℕ) := 8*L*(L+1)+4+2*(10*L)

def splitVars (t : Task) (L : ℕ) (h : 10*L ≤ t.dim) :
    Fin (10*L) ⊕ Fin (t.dim-10*L) ≃ t.vars.carrier :=
  finSumFinEquiv.trans ((finCongr (Nat.add_sub_of_le h)).trans t.order)

/-- A complete internal node with the circuits that run on descent
and ascent. The children are again ordinary evaluation tasks. -/
structure Transition (t : Task) (m L : ℕ) (D : ℝ) where
  labels : Index
  children : labels.carrier → Task
  stop : labels.carrier → Bool
  preWork : Index
  postWork : Index
  pre : Bits t.In →ₗ[Bit] Bits (FamilyIn children)
  post : Bits (FamilyOut children) →ₗ[Bit] Bits t.Out
  A : CleanAddition pre preWork.carrier
  B : CleanAddition post postWork.carrier
  correct : post.comp ((familyValue children).comp pre) = t.value
  groups : Groups (Fin (10*L)) (Fin (t.dim-10*L)) t.cap m L D
  ordered : ∀ i, (groups i).order = rowOrders (Equiv.refl _) (Equiv.refl _) i
  indices : NodeKey m (10*L) (t.dim-10*L) t.cap ≃ labels.carrier
  numbering : ∀ j, taskCode (children (indices j)) (stop (indices j)) = nodeCode j
  entry : FamilyIn children ≃ NextInputs groups
  exit : FamilyOut children ≃ (Σ i, (groups i).request.bank.carrier)
  connected : ChildPorts.mk labels children stop indices entry exit = groupPorts groups
  enough : 10*L ≤ t.dim
  descent : ∃ w : PrepWork groups ≃ preWork.carrier,
      let v := renameActive (splitVars t L enough) t.cap
      (∀ x, pre x = prepMap groups (x ∘ v) ∘ entry) ∧
      A.layers = CNOT.embedLayers (v.sumCongr (entry.symm.sumCongr w)).toEmbedding
        (prepRows (Equiv.refl _) (Equiv.refl _) groups)
  ascent : ∃ w : (Σ i, (groups i).scratch.carrier) ≃ postWork.carrier,
      let u := renameSet (splitVars t L enough)
      B.layers = CNOT.embedLayers (exit.symm.sumCongr (u.sumCongr w)).toEmbedding
        (returnRows t.cap (cardOrder (Equiv.refl _)) (cardOrder (Equiv.refl _))
          (fun i => (groups i).B) (2*(L*(L+1))+5))
  preDepth : A.layers.length = 12*(10*L+1)+12
  preGates : A.layers.flatten.length ≤ Fintype.card t.In * coefficientFactor (10*L+1)
  preSpace : Fintype.card preWork.carrier ≤ Fintype.card t.In * coefficientFactor (10*L+1)
  preOutput : Fintype.card (FamilyIn children) ≤ 2 * Fintype.card t.In
  postDepth : B.layers.length = combineDepth L
  postGates : B.layers.flatten.length ≤ combineSize L * t.volume
  postSpace : Fintype.card postWork.carrier ≤ 4*t.volume
  shape : ∀ j, (children j).cap ≤ t.cap ∧ (children j).dim + 10*L ≤ t.dim ∧
    t.dim ≤ (children j).dim + (10*L+1)
  live : (∑ j, if stop j then 0 else (children j).volume : ℕ) ≤
    (1-2*(D/(16*m))) * (t.volume : ℝ)
  leaves : (∑ j, if stop j then (children j).volume else 0) ≤
    (10*L+1)*(2^(t.dim-10*L)*m^3)

variable {m L : ℕ} {D : ℝ}

theorem makeTransition (t : Task) (hm : m ≤ 2^L) (hd : 8 ≤ D)
    (ht : t.dim ≤ m) (hu : 1 < t.dim - 10*L)
    (hgap : (t.cap : ℝ) ≤ ((t.dim-10*L : ℕ) : ℝ)/2 - D/2) :
    Nonempty (Transition t m L D) := by
  let P := Fin (10*L)
  let U := Fin (t.dim-10*L)
  have hp : Fintype.card P = 10*L := Fintype.card_fin _
  have hc : Fintype.card U = t.dim-10*L := Fintype.card_fin _
  have he : Fintype.card (P ⊕ U) = t.dim := by rw [Fintype.card_sum,hp,hc]; omega
  have hv : 2^(Fintype.card U + Fintype.card P) = t.volume := by
    rw [add_comm,← Fintype.card_sum,he]; rfl
  let e : P ⊕ U ≃ t.vars.carrier := finSumFinEquiv.trans
    ((finCongr (by change 10*L+(t.dim-10*L) = t.dim; omega)).trans t.order)
  obtain ⟨Q,hQ⟩ := planNode P U (Equiv.refl _) (Equiv.refl _) t.cap m L D hp (by omega) (by omega) hm hd (by rwa [hc])
  let i := childEntry Q
  let o := childExit Q
  have hw := childWiring Q
  obtain ⟨A,da,ga,wa,ha⟩ := prepCircuit (Equiv.refl P) (Equiv.refl U) Q
  obtain ⟨G,B,hg,db,gb,wb,hb⟩ := combineNode (cardOrder (Equiv.refl P))
    (cardOrder (Equiv.refl U)) Q
  let v := renameActive e t.cap
  let u := renameSet e
  let A' := A.reindex v i.symm
  let B' := B.reindex o.symm u
  obtain ⟨ga',da'⟩ := A.reindex_resources v i.symm
  obtain ⟨gb',db'⟩ := B.reindex_resources o.symm u
  have hi : Fintype.card (Active (P ⊕ U) t.cap) = Fintype.card t.In :=
    Fintype.card_congr v
  have hδ : 0 ≤ 1-2*(D/(16*m)) := by
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmu : ((t.dim-10*L : ℕ) : ℝ) ≤ m := by exact_mod_cast (show t.dim-10*L ≤ m by omega)
    have : D/(16*m) ≤ (1:ℝ)/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  obtain ⟨hl,hdirect⟩ := nodeVolumes Q hδ
  obtain ⟨hdv,hlv⟩ := childTotals Q
  refine ⟨⟨⟨Label Q⟩,subtask Q,stops Q,⟨PrepWork Q⟩,⟨Σ j, (Q j).scratch.carrier⟩,
    _,_,A',B',?_,Q,hQ,(groupPorts Q).index,groupPorts_code Q,
    i,o,rfl,by omega,⟨Equiv.refl _,fun _ => rfl,by rw [← ha]; rfl⟩,
    ⟨Equiv.refl _,by rw [← hb]; rfl⟩,da'.trans da,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply LinearMap.ext
    intro x
    let z := prepMap Q (x ∘ v)
    have hy : familyValue (subtask Q) (z ∘ i) ∘ o.symm = nextMap Q z := by
      change CleanAddition.blockMap _ (z ∘ i) ∘ o.symm = _
      rw [← hw z]
      funext j
      exact congrArg (nextMap Q z) (o.apply_symm_apply j)
    change G (familyValue (subtask Q) (z ∘ i) ∘ o.symm) ∘ u.symm = t.value x
    rw [hy]
    have hz : G (nextMap Q z) = eval (P ⊕ U) t.cap (x ∘ v) := by
      rw [← hg,← prepCorrect]
      rfl
    rw [hz,renameEval]
    funext j
    change eval t.vars.carrier t.cap x (u (u.symm j)) = _
    rw [u.apply_symm_apply]
    rfl
  · exact ga'.le.trans (ga.trans_eq (by rw [hi]))
  · exact wa.trans_eq (by rw [hi])
  · exact (Fintype.card_congr i).le.trans
      ((prepStorage Q (by linarith)).trans_eq (by rw [hi]))
  · exact db'.trans (db.trans (by rw [hp]; rfl))
  · exact gb'.le.trans (gb.trans_eq (by rw [hv,hp]; rfl))
  · exact wb.trans_eq (by rw [hv])
  · intro j
    obtain ⟨h₁,h₂,h₃⟩ := childShape Q j
    refine ⟨h₁,?_,?_⟩ <;> omega
  · rw [hlv]
    have hvol : (2:ℝ)^(Fintype.card U + Fintype.card P) = t.volume := by exact_mod_cast hv
    rwa [← hvol]
  · rw [hdv]
    exact hdirect.trans_eq (by rw [hp,hc])

end
end QLDPCEncoding.AdditiveFFT
