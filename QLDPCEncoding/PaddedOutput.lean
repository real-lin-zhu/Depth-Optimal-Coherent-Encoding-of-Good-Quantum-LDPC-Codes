import QLDPCEncoding.TableProgram

/-! Reversible addition to a padded output followed by an in-place
linear transform. Conjugation makes the construction valid on an
arbitrary initial target without a second table. -/
namespace QLDPCEncoding.CleanAddition
noncomputable section
open scoped Classical
variable {I J K W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq W]

def padTarget (e : J ↪ K) : Bits J →ₗ[Bit] Bits K :=
  LinearMap.pi fun k => if h : k ∈ Set.range e then LinearMap.proj h.choose else 0

omit [DecidableEq J] [DecidableEq K] in
theorem padTargetAt (e : J ↪ K) (x : Bits J) (j : J) : padTarget e x (e j) = x j := by
  simp [padTarget]

omit [DecidableEq J] [DecidableEq K] in
theorem padTargetOff (e : J ↪ K) (x : Bits J) (k : K) (h : k ∉ Set.range e) :
    padTarget e x k = 0 := by
  simp only [padTarget,LinearMap.pi_apply,dif_neg h,LinearMap.zero_apply]

variable {T : Bits I →ₗ[Bit] Bits J}

def padPlacement (e : J ↪ K) : AdditionWires I J W ↪ AdditionWires I K W :=
    ⟨Sum.elim Sum.inl (Sum.elim (fun j => .inr (.inl (e j))) (fun w => .inr (.inr w))),
      by rintro (i|j|w) (a|b|c) h <;> simp [e.injective.eq_iff] at h <;> simp [h]⟩

theorem padded (A : CleanAddition T W) (e : J ↪ K) :
    ∃ B : CleanAddition ((padTarget e).comp T) W,
      B.layers.length = A.layers.length ∧
      B.layers.flatten.length = A.layers.flatten.length ∧
      B.layers = CNOT.embedLayers (padPlacement e) A.layers := by
  let f := padPlacement (I := I) (W := W) e
  let D := (TableProgram.stage A).place f
  refine ⟨⟨D.layers,D.valid,?_⟩,TableProgram.placeDepth _ _,TableProgram.placeGates _ _,rfl⟩
  intro x y
  let v := additionWord x y (0 : Bits W)
  have h : v ∘ f = additionWord x (y ∘ e) 0 := by
    funext p; rcases p with i|j|w <;> rfl
  obtain ⟨hr,ho⟩ := TableProgram.stageRun A f v x (y ∘ e) h
  funext p
  rcases p with i|k|w
  · exact congrFun hr (.inl i)
  · change D.run v (.inr (.inl k)) = y k + padTarget e (T x) k
    by_cases he : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := he
      rw [padTargetAt]
      exact congrFun hr (.inr (.inl j))
    · rw [padTargetOff _ _ _ he,add_zero]
      exact ho _ (by
        rintro ⟨i|j|w,hp⟩
        · cases hp
        · exact he ⟨j,Sum.inl.inj (Sum.inr.inj hp)⟩
        · cases hp)
  · exact congrFun hr (.inr (.inr w))

def outputOnly : J ↪ AdditionWires I J W :=
  ⟨fun j => .inr (.inl j),by intro x y h; simpa using h⟩

theorem targetRun (D : TableProgram J) (x : Bits I) (y : Bits J) (w : Bits W) :
    (D.place outputOnly).run (additionWord x y w) = additionWord x (D.run y) w := by
  funext p
  rcases p with i|j|u
  · apply TableProgram.placeOff; rintro ⟨t,h⟩; cases h
  · exact congrFun (TableProgram.placeRun outputOnly D (additionWord x y w)) j
  · apply TableProgram.placeOff; rintro ⟨t,h⟩; cases h

theorem postTransform (A : CleanAddition T W) (D : TableProgram J) :
    ∃ B : CleanAddition ((CNOT.linearRun D.layers.flatten).comp T) W,
      B.layers.length = A.layers.length + 2*D.depth ∧
      B.layers.flatten.length = A.layers.flatten.length + 2*D.gates ∧
      B.layers = CNOT.embedLayers outputOnly (CNOT.reverseLayers D.layers) ++
        A.layers ++ CNOT.embedLayers outputOnly D.layers := by
  let f := outputOnly (I := I) (J := J) (W := W)
  let L := ((D.undo.place f).seq (TableProgram.stage A)).seq (D.place f)
  have back (y : Bits J) : D.run (D.undo.run y) = y := by
    have h := CNOT.run_reverse_run D.layers.flatten.reverse y
    rw [List.reverse_reverse] at h
    simpa only [TableProgram.run,TableProgram.undo,CNOT.flatten_reverseLayers] using h
  have hr (x : Bits I) (y : Bits J) :
      L.run (additionWord x y 0) =
        additionWord x (y + ((CNOT.linearRun D.layers.flatten).comp T) x) 0 := by
    simp only [L,f,TableProgram.seqRun,targetRun]
    rw [show (TableProgram.stage A).run _ = _ from A.run x (D.undo.run y),targetRun]
    have add (u v : Bits J) : D.run (u+v) = D.run u + D.run v := by
      simp only [TableProgram.run,← CNOT.linearRun_apply,map_add]
    rw [add,back,LinearMap.comp_apply,CNOT.linearRun_apply]
    rfl
  refine ⟨⟨L.layers,L.valid,hr⟩,?_,?_,rfl⟩
  all_goals
    first | change L.depth = _ | change L.gates = _
    simp only [L,TableProgram.seqDepth,TableProgram.seqGates,TableProgram.placeDepth,
      TableProgram.placeGates]
    simp only [TableProgram.depth,TableProgram.gates,TableProgram.stage,
      TableProgram.undo,CNOT.flatten_reverseLayers,List.length_reverse]
    try simp only [CNOT.reverseLayers,List.length_map,List.length_reverse]
    omega

end
end QLDPCEncoding.CleanAddition
