import QLDPCEncoding.CNOTTranspose
import QLDPCEncoding.LineUpdate

namespace QLDPCEncoding

namespace CNOT

variable {W T : Type*}

def embedLayers (e : W ↪ T) (layers : List (List (CNOT W))) : List (List (CNOT T)) :=
  layers.map (List.map (embed e))

@[simp] theorem embedLayers_depth (e : W ↪ T) (layers : List (List (CNOT W))) :
    (embedLayers e layers).length = layers.length := by simp [embedLayers]

theorem flatten_embedLayers (e : W ↪ T) (layers : List (List (CNOT W))) :
    (embedLayers e layers).flatten = layers.flatten.map (embed e) := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    change layer.map (embed e) ++ (embedLayers e rest).flatten = (layer ++ rest.flatten).map (embed e)
    rw [ih, List.map_append]

@[simp] theorem embedLayers_gateCount (e : W ↪ T) (layers : List (List (CNOT W))) :
    (embedLayers e layers).flatten.length = layers.flatten.length := by
  rw [flatten_embedLayers, List.length_map]

theorem embed_disjoint (e : W ↪ T) {a b : CNOT W} (h : a.Disjoint b) :
    (embed e a).Disjoint (embed e b) :=
  ⟨fun h' => h.1 (e.injective h'), fun h' => h.2.1 (e.injective h'),
    fun h' => h.2.2.1 (e.injective h'), fun h' => h.2.2.2 (e.injective h')⟩

theorem embedLayers_valid (e : W ↪ T) {layers : List (List (CNOT W))}
    (h : ValidLayers layers) : ValidLayers (embedLayers e layers) := by
  intro layer hl
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hl
  exact (h orig ho).map _ fun _ _ hd => embed_disjoint e hd

end CNOT

theorem CNOT.run_embedLayers_equiv {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (layers : List (List (CNOT W))) (x : Bits V) :
    CNOT.run (CNOT.embedLayers e.toEmbedding layers).flatten x ∘ e =
      CNOT.run layers.flatten (x ∘ e) := by
  rw [CNOT.flatten_embedLayers]
  exact CNOT.run_embed e.toEmbedding layers.flatten x

end QLDPCEncoding
