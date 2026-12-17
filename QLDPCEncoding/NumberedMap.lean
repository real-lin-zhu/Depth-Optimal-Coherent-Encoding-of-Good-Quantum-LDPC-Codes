import QLDPCEncoding.DirectParity

namespace QLDPCEncoding.RowMap
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    {m n p q : ℕ} (i : Fin n ≃ I) (j : Fin m ≃ J)
    (hp : n ≤ 2^p) (hq : m ≤ 2^q) (M : Matrix J I Bit)

private def place (I J : Type) : GatePlacement I J (I ⊕ J) :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,⟨Sum.inr,Sum.inr_injective⟩,fun _ _ => Sum.inl_ne_inr⟩

set_option synthInstance.maxSize 2048

def numberedLink : CleanAddition (links (slot i hp) (slot j hq) M).linear Empty := by
  let site := place (I × Finset (Fin q)) (J × Finset (Fin p))
  let edges := links (slot i hp) (slot j hq) M
  have facts := site.permuted_matching edges (orderedLinks_perm i j _ _ M)
  refine CleanAddition.ofTwoRegisters [(orderedLinks i j (slot i hp) (slot j hq) M).value.map site.gate] ?_ ?_
  · intro l h
    rw [List.mem_singleton.mp h]
    exact facts.1
  · intro x y
    rw [List.flatten_singleton,facts.2.2]
    funext t
    cases t with
    | inl k => exact site.run_emit_off_target edges _ _ (fun _ => Sum.inr_ne_inl)
    | inr k => exact site.run_emit_target edges _ k

theorem numberedLink_cost :
    (numberedLink i j hp hq M).layers.length = 1 ∧
    (numberedLink i j hp hq M).layers.flatten.length ≤ m*n := by
  have h : ((orderedLinks i j (slot i hp) (slot j hq) M).value.map (place (I × Finset (Fin q)) (J × Finset (Fin p))).gate).length ≤ m*n := by
    rw [List.length_map]
    dsimp only [orderedLinks]
    rw [List.length_map]
    apply (List.length_filter_le _ _).trans
    rw [List.length_product,List.length_finRange,List.length_finRange]
  unfold numberedLink
  simp only [CleanAddition.ofTwoRegisters,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,
    List.length_singleton,List.flatten_singleton]
  exact ⟨trivial,h⟩

abbrev LocalWork (I J : Type) (p q : ℕ) :=
  (I × Finset (Fin q)) ⊕ ((I × Empty) ⊕
    ((J × Finset (Fin p)) ⊕ (Empty ⊕ (J × Empty))))

instance localWorkDec : DecidableEq (LocalWork I J p q) := by
  unfold LocalWork
  infer_instance

def mapLayers : List (List (CNOT (AdditionWires I J (LocalWork I J p q)))) :=
  CleanAddition.composeLayers (numberedCopies i q).layers
    (CleanAddition.composeLayers (numberedLink i j hp hq M).layers
      (BorrowedReadout.backwards (numberedCopies j p)))

def numberedMap : CleanAddition M.mulVecLin (LocalWork I J p q) := by
  refine ⟨mapLayers i j hp hq M,?_,?_⟩
  · exact ((numberedCopies i q).compose ((numberedLink i j hp hq M).compose
      (numberedCopies j p).directTranspose)).valid
  · intro x y
    rw [← factor (slot i hp) (slot j hq) M]
    exact ((numberedCopies i q).compose ((numberedLink i j hp hq M).compose
      (numberedCopies j p).directTranspose)).run x y

theorem numberedMap_cost :
    (numberedMap i j hp hq M).layers.length = 4*q+2*p+5 ∧
    (numberedMap i j hp hq M).layers.flatten.length ≤
      2 * copyCost n q + 2*(m*n) + copyCost m p := by
  obtain ⟨g,d⟩ := (numberedCopies i q).compose_resources
    ((numberedLink i j hp hq M).compose (numberedCopies j p).directTranspose)
  obtain ⟨g',d'⟩ := (numberedLink i j hp hq M).compose_resources (numberedCopies j p).directTranspose
  obtain ⟨da,ga⟩ := numberedCopies_cost i q
  obtain ⟨db,gb⟩ := numberedLink_cost i j hp hq M
  obtain ⟨dc,gc⟩ := numberedCopies_cost j p
  obtain ⟨dt,gt⟩ := (numberedCopies j p).directCost
  unfold numberedMap
  dsimp only
  have gg : (mapLayers i j hp hq M).flatten.length = _ := g
  have dd : (mapLayers i j hp hq M).length = _ := d
  rw [gg,dd,g',d',dt,gt,da,db,dc]
  constructor <;> omega

end QLDPCEncoding.RowMap
