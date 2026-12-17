import QLDPCEncoding.StageMoves

namespace QLDPCEncoding.TailProjection.StageMoves
open TailEvaluation AdditiveFFT DegreeCorrection

variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Finset (Finset I)) (j : VisitOrder (J × E)) (e : J × E ↪ R × E)
    (a : Layers (AdditionWires (J × E) (R × E) Empty))
    (z : Layers (AdditionWires (R × E) (R × E) (R × Empty)))
    {p : ℕ} (b : Layers (AdditionWires (R × E) (R × E) (SiteWork E R p)))

/-- The initial padding copy, two levels of links, and the final
forward, copy and reverse passes over the linked program. -/
def rank :=
  let left := slots a + slots z
  let right := slots b + slots z
  let copy := 1+2*j.items.length
  (⟨rankRows E j e a z b,6*slots a + 4*left+4*right+4*(left+right) +
    6*(left+right) + 2*copy + 4*(2*(left+right)+copy)⟩ :
    Counted (Layers (AdditionWires (J × E) (J × E) (RankWork E R p))))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rank_slots :
    slots (rank E j e a z b).value =
      2*(slots a+slots z+(slots b+slots z)) + (1+2*j.items.length) := by
  simp only [rank,rankRows,Pass.publish,Pass.link,Pass.start,slots,List.length_append,
    List.flatten_append,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount,
    CNOT.flatten_reverseLayers,List.length_reverse,localCopy,List.length_map,
    List.flatten_singleton,List.length_cons,List.length_nil]
  simp only [CNOT.reverseLayers,List.length_map,List.length_reverse,List.length_append,
    CNOT.embedLayers_depth]
  omega

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rank_work :
    (rank E j e a z b).work ≤ 16*slots (rank E j e a z b).value := by
  rw [rank_slots]
  dsimp only [rank]
  omega

variable (h : ClosedBelow E) (v : Fin (Fintype.card I) ≃ I) (o : VisitOrder E)
    (jo : Fin (Fintype.card J) ≃ J) (data : RankData I J) (hp : channels J I ≤ 2^p)

set_option synthInstance.maxSize 8192

def product :=
  let r := channelOrder jo I
  let t := pairOrder E o jo
  let f := slot E J
  let sites := cachedSites E o r (fun s b a => data b.1 a.1 a.2 b.2 s.val) ((channelCard J I).le.trans hp)
  rank E t f (CNOT.embedLayers (CleanAddition.padPlacement f) (copyRows t))
    (scanParallel E h (WireOrder.numbered r).toVisitOrder (WireOrder.numbered v).toVisitOrder o).value
    sites.value

theorem product_work :
    (product E h v o jo data hp).work ≤ 16*slots (productFrom E h v o jo data hp) :=
  rank_work ..

def upper (hd : ClosedBelow (dual E)) :=
  let d := dualOrder E o
  let u := product (dual E) hd v d jo (fun i j => data j i) hp
  let t := pairOrder (dual E) d jo
  let a := transpose t t u.value
  let f := (Equiv.refl J).prodCongr (flip E)
  let g := (f.sumCongr (f.sumCongr (Equiv.refl (HighWork E J p)))).toEmbedding
  (⟨CNOT.embedLayers g a.value,u.work+a.work+2*slots a.value⟩ :
    Counted (Layers (AdditionWires (J × E) (J × E) (HighWork E J p))))

theorem upper_work (hd : ClosedBelow (dual E)) :
    (upper E v o jo data hp hd).work ≤ 16*slots (highFrom E v o jo data hp hd) := by
  let d := dualOrder E o
  let t := pairOrder (dual E) d jo
  let u := product (dual E) hd v d jo (fun i j => data j i) hp
  have hu : u.work ≤ 16*slots u.value := product_work _ _ _ _ _ _ _
  have ht := transpose_work t t u.value
  have hs := transpose_slots t t u.value
  have he : slots (highFrom E v o jo data hp hd) = slots (transpose t t u.value).value := by
    simp only [highFrom,slots,CNOT.embedLayers_depth,CNOT.embedLayers_gateCount]
    rfl
  rw [he]
  change u.work + (transpose t t u.value).work + 2*slots (transpose t t u.value).value ≤ _
  omega

end QLDPCEncoding.TailProjection.StageMoves
