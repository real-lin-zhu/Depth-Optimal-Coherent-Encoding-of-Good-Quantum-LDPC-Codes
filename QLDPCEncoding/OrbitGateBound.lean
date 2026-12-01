import QLDPCEncoding.CNOTTranspose
import QLDPCEncoding.InverseTransferSpread
import QLDPCEncoding.LightCone

/-!
# Support growth and gates in full-orbit CNOT layers
-/

namespace QLDPCEncoding

open QEC.Coding

noncomputable section

namespace CNOT

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
private theorem control_injective_in_layer {layer : List (CNOT W)} (h : layer.Pairwise CNOT.Disjoint)
    {a b : CNOT W} (ha : a ∈ layer) (hb : b ∈ layer) (he : a.control = b.control) : a = b := by
  induction layer with
  | nil => simp at ha
  | cons g gs ih =>
    obtain ⟨hg, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hag | ha
    · rcases List.mem_cons.mp hb with hbg | hb
      · exact hag.trans hbg.symm
      · exact ((hg b hb).1 (hag ▸ he)).elim
    · rcases List.mem_cons.mp hb with hbg | hb
      · exact ((hg a ha).1 (hbg ▸ he.symm)).elim
      · exact ih hs ha hb

omit [Fintype W] in
private theorem nonzero_run_layer {layer : List (CNOT W)} (h : layer.Pairwise CNOT.Disjoint)
    (x : Bits W) (w : W) (hn : run layer x w ≠ 0) :
    x w ≠ 0 ∨ ∃ g ∈ layer, g.target = w ∧ x g.control ≠ 0 := by
  induction layer generalizing x with
  | nil => exact Or.inl hn
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.pairwise_cons.mp h
    rcases ih hgs (g.apply x) hn with ha | ⟨k, hk, hw, hRun⟩
    · by_cases hw : x w = 0
      · by_cases htarget : g.target = w
        · exact Or.inr ⟨g, List.mem_cons_self, htarget, by simpa only [CNOT.apply, hw, htarget, if_true, zero_add] using ha⟩
        · exact (ha (by simp only [CNOT.apply, hw, if_neg htarget, add_zero])).elim
      · exact Or.inl hw
    · have hOff : g.target ≠ k.control := (hg k hk).2.2.2
      exact Or.inr ⟨k, List.mem_cons_of_mem g hk, hw, by simpa only [CNOT.apply, if_neg hOff, add_zero] using hRun⟩

/-- Only an original nonzero control can add a target to the support
in a layer of disjoint CNOT gates. -/
theorem hammingWeight_run_layer_le (layer : List (CNOT W)) (h : layer.Pairwise CNOT.Disjoint) (x : Bits W) :
    HammingWeight (run layer x) ≤ 2 * HammingWeight x := by
  let active := (layer.map fun g => (g.target, g.control)).toFinset.filter fun p => x p.2 ≠ 0
  have hInjective : Set.InjOn Prod.snd (↑active : Set (W × W)) := by
    intro a ha b hb he
    change a ∈ active at ha
    change b ∈ active at hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
    rw [control_injective_in_layer h hg hk he]
  have hCount : active.card ≤ HammingWeight x := by
    rw [← Finset.card_image_of_injOn hInjective]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hs : hammingSupport (run layer x) ⊆ hammingSupport x ∪ active.image Prod.fst := by
    intro i hi
    rcases nonzero_run_layer h x i (Finset.mem_filter.mp hi).2 with hx | ⟨g, hg, ht, hc⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(g.target, g.control),
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩), hc⟩, ht⟩)
  have hBound := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hTargets : (active.image Prod.fst).card ≤ HammingWeight x := Finset.card_image_le.trans hCount
  exact hBound.trans ((Nat.add_le_add le_rfl hTargets).trans_eq (two_mul _).symm)

theorem hammingWeight_run_layers_le (layers : List (List (CNOT W))) (h : ValidLayers layers) (x : Bits W) :
    HammingWeight (run layers.flatten x) ≤ 2 ^ layers.length * HammingWeight x := by
  induction layers generalizing x with
  | nil => simp [run]
  | cons l ls ih =>
    have hTail : ValidLayers ls := fun k hk => h k (List.mem_cons_of_mem l hk)
    rw [List.flatten_cons, run_append]
    refine (ih hTail (run l x)).trans ?_
    rw [List.length_cons, pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hammingWeight_run_layer_le l (h l List.mem_cons_self) x)

theorem depth_of_unit_word_spread (layers : List (List (CNOT W))) (h : ValidLayers layers) (w : W) (d : ℕ)
    (hd : d ≤ HammingWeight (run layers.flatten (Pi.single w 1))) :
    Nat.clog 2 d ≤ layers.length := by
  apply Nat.clog_le_of_le_pow
  exact hd.trans (by simpa only [hammingWeight_unit_word, mul_one] using
    hammingWeight_run_layers_le layers h (Pi.single w 1))

end CNOT

section FullOrbit

variable {W G : Type} [Fintype W] [DecidableEq W] [Group G] [Fintype G] [MulAction G W]

def actedWirePair (u v : W) (g : G) : Finset W := {g • u, g • v}

/-- A free action has at most two group elements giving any fixed
unordered pair under the orbit map. -/
theorem group_size_le_twice_wirePairOrbit (hFree : ∀ w : W, Function.Injective (fun g : G => g • w))
    (u v : W) (hne : u ≠ v) :
    Fintype.card G ≤ 2 * ((Finset.univ : Finset G).image (actedWirePair u v)).card := by
  let orbit := (Finset.univ : Finset G).image (actedWirePair u v)
  let tag (g : G) : Σ p : orbit, {w : W // w ∈ p.val} :=
    ⟨⟨actedWirePair u v g, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ⟨g • u, by simp [actedWirePair]⟩⟩
  have hInj : Function.Injective tag := fun g k he => hFree u
    (congrArg (fun p : Σ p : orbit, {w : W // w ∈ p.val} => p.2.val) he)
  have hCard (p : orbit) : Nat.card {w : W // w ∈ p.val} = 2 := by
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp p.property
    have hn : g • u ≠ g • v := by
      intro he
      exact hne (by simpa only [inv_smul_smul] using congrArg (fun w : W => g⁻¹ • w) he)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← hg, actedWirePair]
    simp [hn]
  have hCount := Nat.card_le_card_of_injective tag hInj
  rw [Nat.card_sigma] at hCount
  change Fintype.card G ≤ 2 * orbit.card
  simpa only [hCard, Nat.card_eq_fintype_card (α := G), Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_id, mul_comm] using hCount

/-- A disjoint CNOT circuit whose every layer contains a full orbit
needs at least half a group order of gates per necessary support layer. -/
theorem fullOrbitCNOT_gate_lower_bound
    (hFree : ∀ w : W, Function.Injective (fun g : G => g • w))
    (layers : List (List (CNOT W))) (hValid : CNOT.ValidLayers layers)
    (hOrbit : ∀ layer ∈ layers, ∃ u v : W, u ≠ v ∧ ∀ g : G, actedWirePair u v g ∈
      layer.map (fun gate => ({gate.control, gate.target} : Finset W)))
    (w : W) (d : ℕ) (hd : d ≤ HammingWeight (CNOT.run layers.flatten (Pi.single w 1))) :
    Fintype.card G * Nat.clog 2 d ≤ 2 * layers.flatten.length := by
  have hLayer (l : List (CNOT W)) (hl : l ∈ layers) : Fintype.card G ≤ 2 * l.length := by
    obtain ⟨u, v, hne, h⟩ := hOrbit l hl
    let pairs := l.map fun gate => ({gate.control, gate.target} : Finset W)
    have hs : (Finset.univ : Finset G).image (actedWirePair u v) ⊆ pairs.toFinset := by
      intro p hp
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
      exact List.mem_toFinset.mpr (h g)
    refine (group_size_le_twice_wirePairOrbit hFree u v hne).trans (Nat.mul_le_mul_left _ ?_)
    calc
      _ ≤ pairs.toFinset.card := Finset.card_le_card hs
      _ ≤ pairs.length := List.toFinset_card_le pairs
      _ = _ := List.length_map _
  have hTotal (seq : List (List (CNOT W)))
      (hSeq : ∀ l ∈ seq, Fintype.card G ≤ 2 * l.length) : Fintype.card G * seq.length ≤ 2 * seq.flatten.length := by
    induction seq with
    | nil => simp
    | cons l ls ih =>
      have hTail (k : List (CNOT W)) (hk : k ∈ ls) : Fintype.card G ≤ 2 * k.length :=
        hSeq k (List.mem_cons_of_mem l hk)
      have h := Nat.add_le_add (hSeq l List.mem_cons_self) (ih hTail)
      simpa [Nat.mul_succ, Nat.mul_add, add_comm] using h
  exact (Nat.mul_le_mul_left _ (CNOT.depth_of_unit_word_spread layers hValid w d hd)).trans (hTotal layers hLayer)

end FullOrbit

end

end QLDPCEncoding
