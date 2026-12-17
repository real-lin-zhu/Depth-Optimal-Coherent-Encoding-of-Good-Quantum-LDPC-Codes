import QLDPCEncoding.OrderedSites
import QLDPCEncoding.RowInterpolation

/-! Physical recombination of the shared rows of Appendix E.2. -/
namespace QLDPCEncoding.AdditiveFFT
section
open BorrowedReadout

variable {K I B U R : Type} [Fintype I] [Fintype B] [Fintype R]
  [DecidableEq I] [DecidableEq B] [DecidableEq R]
  (row : R ↪ U × B × I) (l : List K) (point : U ↪ Path l) (r : ℕ)

abbrev CombineWire (B I R : Type) (l : List K) (r : ℕ) :=
  AdditionWires (Slot B l r I) R (ArrayWire B l I)

def fillPlacement : GatePlacement (Slot B l r I) (Slot B l r I) (CombineWire B I R l r) where
  control := ⟨Sum.inl,Sum.inl_injective⟩
  target := ⟨fun a => .inr (.inr (a.1,a.2.1.val,a.2.2)), by
    rintro ⟨b,p,i⟩ ⟨c,q,j⟩ h
    simp only [Sum.inr.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,h,rfl⟩ := h
    rw [Subtype.ext h]⟩
  separate _ _ := Sum.inl_ne_inr

def samplePlacement : GatePlacement R R (CombineWire B I R l r) where
  control := ⟨fun i => .inr (.inr ((row i).2.1,point (row i).1,(row i).2.2)), by
    intro i j h
    simp only [Sum.inr.injEq,Prod.mk.injEq] at h
    exact row.injective (Prod.ext (point.injective h.2.1) (Prod.ext h.1 h.2.2))⟩
  target := ⟨fun i => .inr (.inl i),by intro a b h; simpa using h⟩
  separate _ _ h := Sum.inr_ne_inl (Sum.inr.inj h)

variable (x : Bits (Slot B l r I)) (y : Bits R) (w : Bits (ArrayWire B l I))

omit [Fintype R] in
theorem copySlots :
    CNOT.run ((fillPlacement l r).emit (copy (Slot B l r I))) (additionWord x y w) =
      additionWord x y (w + fill l r x) := by
  funext p
  rcases p with a | i | ⟨b,t,j⟩
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ h => Sum.inr_ne_inl (Sum.inr.inj h)
  · by_cases ht : rank l t < r
    · let L := fillPlacement (R := R) (I := I) (B := B) l r
      have h := L.run_emit_target (copy _) (additionWord x y w) (b,⟨t,ht⟩,j)
      rw [copy,Matching.linear_ofEquiv] at h
      change _ = w (b,t,j) + fill l r x (b,t,j)
      simp only [fill,LinearMap.coe_mk,AddHom.coe_mk,dif_pos ht]
      exact h
    · rw [GatePlacement.run_emit_off_target _ _ _ _ (by
        rintro ⟨c,p,i⟩ he
        change Sum.inr (Sum.inr (c,p.val,i)) = Sum.inr (Sum.inr (b,t,j)) at he
        have hpt := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj he))).2).1
        exact ht (hpt ▸ p.property))]
      simp [additionWord,fill,ht]

omit [Fintype I] [Fintype B] in
theorem copySamples :
    CNOT.run ((samplePlacement row l point r).emit (copy R)) (additionWord x y w) =
      additionWord x (y + sample row l point w) w := by
  funext p
  rcases p with a | i | j
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ => Sum.inr_ne_inl
  · have h := (samplePlacement row l point r).run_emit_target (copy R) (additionWord x y w) i
    rw [copy,Matching.linear_ofEquiv] at h
    exact h
  · exact GatePlacement.run_emit_off_target _ _ _ _ fun _ h => Sum.inl_ne_inr (Sum.inr.inj h)

def arrayPlacement : ArrayWire B l I ↪ CombineWire B I R l r :=
  ⟨fun t => .inr (.inr t),by intro a b h; simpa using h⟩

omit [Fintype I] [Fintype B] [Fintype R] in
theorem arrayRun (L : List (List (CNOT (ArrayWire B l I)))) :
    CNOT.run (CNOT.embedLayers (arrayPlacement l r) L).flatten (additionWord x y w) =
      additionWord x y (CNOT.run L.flatten w) := by
  rw [CNOT.flatten_embedLayers]
  funext p
  rcases p with a | i | j
  · apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  · apply CNOT.run_embed_off; rintro ⟨b,h⟩; cases h
  · exact congrFun (CNOT.run_embed (arrayPlacement l r) L.flatten (additionWord x y w)) j

/- One padded field array suffices. The copy layers occur twice
and the output selection occurs once between the two transforms. -/
variable {m n : ℕ} (rows : Fin m ≃ R) (cols : Fin n ≃ Slot B l r I)

def combineLayers (L : List (List (CNOT (ArrayWire B l I)))) :=
  let P := localCopy (fillPlacement (R := R) l r) (sites cols)
  let Q := localCopy (samplePlacement row l point r) (sites rows)
  let e := arrayPlacement (B := B) (I := I) (R := R) l r
  [P] ++ CNOT.embedLayers e L ++ [Q] ++
    CNOT.embedLayers e (CNOT.reverseLayers L) ++ [P]

theorem combineCircuit (L : List (List (CNOT (ArrayWire B l I)))) (hv : CNOT.ValidLayers L) :
    ∃ A : CleanAddition (rowMap row l point L r) (ArrayWire B l I),
      A.layers = combineLayers row l point r rows cols L ∧
      A.layers.length = 2*L.length + 3 ∧
      A.layers.flatten.length =
        2*L.flatten.length + 2*Fintype.card (Slot B l r I) + Fintype.card R := by
  let P := localCopy (fillPlacement (R := R) l r) (sites cols)
  let Q := localCopy (samplePlacement row l point r) (sites rows)
  let e := arrayPlacement (B := B) (I := I) (R := R) l r
  let F := [P] ++ CNOT.embedLayers e L ++ [Q] ++
    CNOT.embedLayers e (CNOT.reverseLayers L) ++ [P]
  obtain ⟨vp,dp,hp⟩ := localCopy_spec (fillPlacement (R := R) l r) _ (sites_spec cols)
  obtain ⟨vq,dq,hq⟩ := localCopy_spec (samplePlacement row l point r) _ (sites_spec rows)
  have valid : CNOT.ValidLayers F := by
    intro m h
    simp only [F,List.mem_append,List.mem_singleton] at h
    rcases h with (((rfl|h)|rfl)|h)|rfl
    · exact vp
    · exact CNOT.embedLayers_valid _ hv _ h
    · exact vq
    · exact CNOT.embedLayers_valid _ (CNOT.reverseLayers_valid hv) _ h
    · exact vp
  have hr (a : Bits (Slot B l r I)) (b : Bits R) :
      CNOT.run F.flatten (additionWord a b 0) =
        additionWord a (b + rowMap row l point L r a) 0 := by
    simp only [F,List.flatten_append,List.flatten_singleton,CNOT.run_append,
      P,Q,e,hp,hq,copySlots,arrayRun,copySamples,zero_add,CNOT.flatten_reverseLayers,
      CNOT.run_reverse_run,binary_add_self,rowMap,LinearMap.comp_apply,CNOT.linearRun_apply]
  refine ⟨⟨F,valid,hr⟩,rfl,?_⟩
  simp only [F,List.length_append,List.length_singleton,CNOT.embedLayers_depth,
    List.flatten_append,List.flatten_singleton,CNOT.embedLayers_gateCount,
    CNOT.flatten_reverseLayers,List.length_reverse,P,Q,dp,dq]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse]
  constructor <;> omega

end
end QLDPCEncoding.AdditiveFFT
