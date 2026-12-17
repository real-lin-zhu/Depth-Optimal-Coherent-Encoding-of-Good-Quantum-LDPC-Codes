import QLDPCEncoding.TerminalLayers
import QLDPCEncoding.PaddedOutput

/-! Recombination of an entire parent node, including direct leaves,
large interpolated groups and the final transform on peeled variables. -/
namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open CleanAddition
variable {P U : Type} [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U] (k : ℕ)

def tableOrder : Finset U × Finset P ≃ Finset (P ⊕ U) :=
  (Equiv.prodComm _ _).trans TailEvaluation.partition.symm

variable {X V : Degree P k → Type} [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (V i)]

def childData (H : ∀ i, Bits (RowInput P U k i) →ₗ[Bit] Bits (X i)) :
    Bits (Active (P ⊕ U) k) →ₗ[Bit] Bits (Σ i, X i) :=
  (blockMap H).comp (LinearEquiv.funCongrLeft Bit Bit (inputOrder k).symm).toLinearMap

def returnRows (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    {G : ∀ i, Bits (X i) →ₗ[Bit] Bits (RowOutput P U k i)}
    (A : ∀ i, CleanAddition (G i) (V i)) (n : ℕ) :=
  let raw := (List.range n).map
    (TableProgram.merge (fun i => TableProgram.stage (A i)) (List.finRange _))
  let layout := tableLayout (X := X) (Y := RowOutput P U k) (V := V)
  let pad := padPlacement (I := Σ i, X i) (W := Σ i, V i) (rowAddress (P := P) (U := U) k)
  let mid := CNOT.embedLayers pad (CNOT.embedLayers layout.toEmbedding raw)
  let f := outputOnly (I := Σ i, X i) (W := Σ i, V i) (J := Finset U × Finset P)
  let z := peeledRows po vo
  let e := (Equiv.refl (Σ i, X i)).sumCongr
    ((tableOrder (P := P) (U := U)).sumCongr (Equiv.refl (Σ i, V i)))
  CNOT.embedLayers e.toEmbedding (CNOT.embedLayers f (CNOT.reverseLayers z) ++
    mid ++ CNOT.embedLayers f z)

/-- The class maps may have different inputs. A small class reads a
reserved table. A large class reads shared and residual child tables.
All class combines are concurrent and padding uses no additional gates. -/
theorem nodeReturn (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (H : ∀ i, Bits (RowInput P U k i) →ₗ[Bit] Bits (X i))
    (G : ∀ i, Bits (X i) →ₗ[Bit] Bits (RowOutput P U k i))
    (A : ∀ i, CleanAddition (G i) (V i))
    (h : ∀ i, (G i).comp (H i) = classMap k i)
    (n : ℕ) (hn : ∀ i, (A i).layers.length ≤ n) :
    ∃ (F : Bits (Σ i, X i) →ₗ[Bit] Bits (Finset (P ⊕ U)))
      (B : CleanAddition F (Σ i, V i)),
      F.comp (childData k H) = eval (P ⊕ U) k ∧
      B.layers.length = n + 2*Fintype.card P ∧
      B.layers.flatten.length ≤ (∑ i, (A i).layers.flatten.length) +
        2*(Fintype.card P * 2^(Fintype.card U + Fintype.card P)) ∧
      B.layers = returnRows k po vo A n := by
  obtain ⟨D,lD,dd,gd⟩ := orderedTables _ (List.nodup_finRange _) (fun i => List.mem_finRange i) A n hn
  obtain ⟨E,de,ge,lE⟩ := padded D (rowAddress k)
  obtain ⟨Z,lZ,dz,gz,hz⟩ := peeledCircuit k po vo
  obtain ⟨B,db,gb,lB⟩ := postTransform E Z
  let e := Equiv.refl (Σ i, X i)
  let t := tableOrder (P := P) (U := U)
  obtain ⟨gr,dr⟩ := B.reindex_resources e t
  refine ⟨_,B.reindex e t,?_,?_,?_,?_⟩
  · apply LinearMap.ext
    intro x
    let y := blockMap (classMap (P := P) (U := U) k) (x ∘ (inputOrder k).symm)
    have hc : blockMap G (childData k H x) = y := by
      funext p
      exact congrFun (DFunLike.congr_fun (h p.1)
        (fun z => x ((inputOrder k).symm ⟨p.1,z⟩))) p.2
    have hp : padTarget (rowAddress k) y = unpack k y := by
      funext p
      by_cases hj : p ∈ Set.range (rowAddress k)
      · obtain ⟨j,rfl⟩ := hj
        rw [padTargetAt]
        exact (congrFun (unpackAt k y) j).symm
      · rw [padTargetOff _ _ _ hj,unpackOff _ _ _ hj]
    funext p
    obtain ⟨⟨s,a⟩,rfl⟩ := t.surjective p
    change CNOT.linearRun Z.layers.flatten
      (padTarget (rowAddress k) (blockMap G (childData k H x))) (t.symm (t (s,a))) = _
    rw [hc,hp,t.symm_apply_apply,CNOT.linearRun_apply]
    exact hz x s a
  · rw [dr,db,de,dd,dz]
  · rw [gr,gb,ge,gd]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ gz) _
  · simp only [CleanAddition.reindex,lB,lE,lZ,lD]
    rfl

end
end QLDPCEncoding.AdditiveFFT
