import QLDPCEncoding.EndpointPivots
import QLDPCEncoding.RoutedFace

namespace QLDPCEncoding.SparseReadout
open FastLine AdditiveFFT TailProjection NumericRows

variable {I J : Type} {i j : ℕ} [DecidableEq J]
    (left : Fin i ≃ I) (right : Fin j ≃ J)
    (xs : EdgeList I J) (a : TailImage J)

def readoutKeys (z : NumericRows) :=
  let inside := rename (fun q => i+(j+q)) z.layers
  let port := ladder j (fun q => (i+(j+(j+q)),i+q))
  let u := inside ++ port ++ inside.reverse.map List.reverse
  let v := xs.map (List.map fun p => ((left.symm p.2).val,i+(j+(right.symm p.1).val)))
  v ++ u ++ v ++ u

theorem readoutKeys_eq :
    let f := (tags left right a.1.order).code
    points f (orderedRead xs (numericOrder right) a.2) =
      readoutKeys left right xs (ofRows (numericOrder right) a) := by
  intro f
  let o := numericOrder right
  have hl : o.items.length = j := (Ordinals.numbered right).length
  have he (t : J) : (WireOrder.labels o).code t = (right.symm t).val :=
    (Ordinals.numbered right).code t
  have hp : points f (CNOT.embedLayers place a.2) =
      rename (fun q => i+(j+q)) (ofRows o a).layers := by
    apply embed
    rintro (x|x|w)
    · change i+(j+(right.symm x).val) = i+(j+(WireOrder.labels o).code x)
      rw [he]
    · change i+(j+(j+(right.symm x).val)) = i+(j+(o.items.length+(WireOrder.labels o).code x))
      rw [hl,he]
    · let q := a.1.order.code w
      change i+(j+(j+(j+q))) = i+(j+(o.items.length+(o.items.length+q)))
      rw [hl]
  have hr : points f (CNOT.embedLayers place (CNOT.reverseLayers a.2)) =
      (points f (CNOT.embedLayers place a.2)).reverse.map List.reverse := by
    rw [← backwards]
    simp only [CNOT.reverseLayers,CNOT.embedLayers,List.map_reverse,List.map_map,Function.comp_def]
  have hu : points f [localCopy readout o.items] =
      ladder j (fun q => (i+(j+(j+q)),i+q)) := by
    have h : List.range j = o.items.map (fun t => (right.symm t).val) :=
      Eq.symm (Ordinals.numbered right)
    rw [ladder,h]
    simp only [points,localCopy,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rfl
  have hv : points f (loadList load xs) =
      xs.map (List.map fun p => ((left.symm p.2).val,i+(j+(right.symm p.1).val))) := by
    simp only [points,loadList,List.map_map,Function.comp_def]
    rfl
  erw [orderedRead,points_append,points_append,points_append,points_append,points_append,
    hr,hp,hu,hv]
  rfl

end QLDPCEncoding.SparseReadout
