import QLDPCEncoding.TannerIndexedMoves
import QLDPCEncoding.TannerParallelMoves

/-!
# A bounded set of inputs for each parallel decoder output

Only grids incident to the output face can update it. Their selection
depends on four conflict passes, with one additional overlap step per pass.
-/

namespace QLDPCEncoding.Tanner

open QEC.Coding

noncomputable section

variable {A B G : Type} [Group G] [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  (L : PairedLabels A G) (R : PairedLabels B G) {CA : LinearCode Bit A} {CB : LinearCode Bit B}

private def gridsAtFace (p : Face A B G) : Finset (Vertex G) :=
  Finset.univ.image fun k : Bool × Bool => faceVertex L R k.1 k.2 p

private theorem mem_gridsAtFace (p : Face A B G) (v : Vertex G) : v ∈ gridsAtFace L R p ↔ p ∈ gridFaces L R v := by
  rw [mem_gridFaces]
  constructor
  · intro hv
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
    rfl
  · intro hv
    exact Finset.mem_image.mpr ⟨(v.1, v.2.1), Finset.mem_univ _, hv⟩

/-- All visible input bits needed to update one physical face. -/
def parallelFaceInputs (p : Face A B G) : Finset (Face A B G) :=
  insert p ((gridsAtFace L R p).biUnion fun v => (gridsWithin L R 4 v).biUnion (gridFaces L R))

theorem card_parallelFaceInputs_le (p : Face A B G) (hΔ : Fintype.card B = Fintype.card A) :
    (parallelFaceInputs L R p).card ≤ 1 + 4 * (1 + 3 * Fintype.card A ^ 2) ^ 4 * Fintype.card A ^ 2 := by
  let D := Fintype.card A
  let H := 1 + 3 * D ^ 2
  have hgrid (v : Vertex G) : ((gridsWithin L R 4 v).biUnion (gridFaces L R)).card ≤ H ^ 4 * D ^ 2 := by
    calc
      _ ≤ ∑ u ∈ gridsWithin L R 4 v, (gridFaces L R u).card := Finset.card_biUnion_le
      _ = (gridsWithin L R 4 v).card * D ^ 2 := by simp [card_gridFaces, hΔ, D, pow_two]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_gridsWithin_le L R 4 v hΔ)
  have hfour : (gridsAtFace L R p).card ≤ 4 := by
    unfold gridsAtFace
    exact Finset.card_image_le.trans (by simp [Fintype.card_prod])
  calc
    _ ≤ ((gridsAtFace L R p).biUnion fun v => (gridsWithin L R 4 v).biUnion (gridFaces L R)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (∑ v ∈ gridsAtFace L R p, ((gridsWithin L R 4 v).biUnion (gridFaces L R)).card) + 1 :=
      Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _ ∈ gridsAtFace L R p, H ^ 4 * D ^ 2) + 1 := Nat.add_le_add_right (Finset.sum_le_sum fun v _ => hgrid v) _
    _ = (gridsAtFace L R p).card * (H ^ 4 * D ^ 2) + 1 := by simp
    _ ≤ 4 * (H ^ 4 * D ^ 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hfour) _
    _ = _ := by dsimp only [D, H]; ring

private theorem parallelPatchSum_congr (p : Face A B G) (z z' : Bits (Face A B G))
    (hz : ∀ q ∈ parallelFaceInputs L R p, z q = z' q) (patch : Bits (Face A B G) → Vertex G → Bit)
    (hlocal : ∀ v, restrictCorner L R v z = restrictCorner L R v z' → patch z v = patch z' v)
    (hoff : ∀ (w : Bits (Face A B G)) v, p ∉ gridFaces L R v → patch w v = 0) :
    (∑ v ∈ selectParallelGrids L R (improvingVertices L R CA CB z), patch z v) =
      ∑ v ∈ selectParallelGrids L R (improvingVertices L R CA CB z'), patch z' v := by
  let selected (w : Bits (Face A B G)) := selectParallelGrids L R (improvingVertices L R CA CB w)
  have hsum (w : Bits (Face A B G)) : (∑ v ∈ selected w, patch w v) =
      ∑ v ∈ gridsAtFace L R p, if v ∈ selected w then patch w v else 0 := by
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_subset (fun v hv => (Finset.mem_filter.mp hv).2)
    intro v hv hn
    apply hoff w v
    exact fun hp => hn (Finset.mem_filter.mpr ⟨(mem_gridsAtFace L R p v).mpr hp, hv⟩)
  change (∑ v ∈ selected z, patch z v) = ∑ v ∈ selected z', patch z' v
  rw [hsum, hsum]
  apply Finset.sum_congr rfl
  intro v hv
  have hnear (u : Vertex G) (hu : u ∈ gridsWithin L R 4 v) : restrictCorner L R u z = restrictCorner L R u z' := by
    funext ⟨a, b⟩
    change z (faceAt L R u a b) = z' (faceAt L R u a b)
    have hg : faceAt L R u a b ∈ gridFaces L R u := (mem_gridFaces L R u _).mpr (faceVertex_faceAt L R u a b)
    exact hz _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr ⟨u, hu, hg⟩⟩))
  have hm : v ∈ selected z ↔ v ∈ selected z' :=
    mem_selectParallelGrids_congr L R _ _ v (fun u hu => mem_improvingVertices_congr L R u z z' (hnear u hu))
  simp only [hm, hlocal v (hnear v (mem_gridsWithin_self L R 4 v))]

theorem parallelVisibleStep_congr (allowed : List (VertexMove (G := G) CA CB)) (p : Face A B G)
    (z z' : Bits (Face A B G)) (h : ∀ q ∈ parallelFaceInputs L R p, z q = z' q) :
    parallelVisibleStep L R allowed z p = parallelVisibleStep L R allowed z' p := by
  simp only [parallelVisibleStep, Pi.add_apply, Finset.sum_apply]
  rw [h p (Finset.mem_insert_self _ _)]
  apply congrArg (fun x => z' p + x)
  apply parallelPatchSum_congr L R p z z' h (fun w v => (parallelMoveAt L R allowed w v).effect L R p)
  · intro v hv
    rw [parallelMoveAt_congr L R allowed v z z' hv]
  · intro w v hv
    exact (parallelMoveAt L R allowed w v).effect_zero_off_grid L R (by rwa [parallelMoveAt_vertex L R allowed w v])

theorem parallelReadoutStep_congr (allowed : List (VertexMove (G := G) CA CB)) (side : Bool) (p : Face A B G)
    (z z' : Bits (Face A B G)) (h : ∀ q ∈ parallelFaceInputs L R p, z q = z' q) :
    parallelReadoutStep L R allowed side z p = parallelReadoutStep L R allowed side z' p := by
  simp only [parallelReadoutStep, Finset.sum_apply]
  apply parallelPatchSum_congr L R p z z' h (fun w v => (parallelMoveAt L R allowed w v).readout L R side p)
  · intro v hv
    rw [parallelMoveAt_congr L R allowed v z z' hv]
  · intro w v hv
    exact (parallelMoveAt L R allowed w v).readout_zero_off_grid L R side (by rwa [parallelMoveAt_vertex L R allowed w v])

end

end QLDPCEncoding.Tanner
