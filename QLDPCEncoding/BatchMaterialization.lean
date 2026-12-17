import QLDPCEncoding.BatchJobs

namespace QLDPCEncoding.TableProgram

variable {K : Type} {W : K → Type} (P : ∀ k, Counted (TableProgram (W k)))

/-- Generate and tag each component once before collecting equal-depth
layers. The work counts the supplied program cost, layer visits, and
gate embeddings. -/
def tag (k : K) : Counted (List (List (CNOT (Σ i, W i)))) :=
  let t := P k
  ⟨CNOT.embedLayers (slot k) t.value.layers, t.work + 1 + t.value.depth + t.value.gates⟩

/-- Each linked-list lookup visits at most j+1 cells. Copying the
selected gates into the concatenated layer takes one step per gate. -/
def collectLayer {Z : Type} (ts : List (List (List (CNOT Z)))) (j : ℕ) :
    Counted (List (CNOT Z)) :=
  let l := ts.flatMap fun t => t[j]?.getD []
  ⟨l,1 + ts.length*(j+2) + l.length⟩

def materialize (ks : List K) (n : ℕ) := do
  let ts ← Counted.scan ks (tag P)
  Counted.scan (List.range n) (collectLayer ts)

theorem collect_eq (ks : List K) (j : ℕ) :
    (collectLayer ((Counted.scan ks (tag P)).value) j).value =
      merge (fun k => (P k).value) ks j := by
  simp only [Counted.scan_value,collectLayer,List.flatMap_map,merge]
  apply congrArg (fun f => ks.flatMap f)
  funext k
  simp only [tag,CNOT.embedLayers,List.getElem?_map,layerAt]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem materialize_eq (ks : List K) (hn : ks.Nodup) (n : ℕ) :
    (materialize P ks n).value =
      (inOrder (fun k => (P k).value) ks hn n).layers := by
  simp only [materialize,Counted.bind_value,Counted.scan_value (List.range n),collect_eq,inOrder]

theorem materialize_work (ks : List K) (n b g : ℕ)
    (hw : ∀ k ∈ ks, (P k).work ≤ b)
    (hd : ∀ k ∈ ks, (P k).value.depth ≤ n)
    (hg : ∀ k ∈ ks, (P k).value.gates ≤ g) :
    (materialize P ks n).work ≤ ks.length*(b+1+n+g) +
      n*(1 + ks.length*(n+2) + ks.length*g) := by
  rw [materialize,Counted.bind_work]
  apply Nat.add_le_add
  · apply Counted.scan_work_le
    intro k hk
    change (P k).work + 1 + (P k).value.depth + (P k).value.gates ≤ _
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (hw k hk) _) (hd k hk)) (hg k hk)
  · generalize ht : (Counted.scan ks (tag P)).value = ts
    have hl : ts.length = ks.length := by rw [← ht,Counted.scan_value,List.length_map]
    have hb : ∀ t ∈ ts, t.flatten.length ≤ g := by
      rw [← ht,Counted.scan_value]
      intro t h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      simp only [tag,CNOT.embedLayers_gateCount]
      exact hg k hk
    apply (Counted.scan_work_le _ _ (1 + ks.length*(n+2) + ks.length*g) ?_).trans_eq
      (by rw [List.length_range])
    intro j hj
    have hj' := List.mem_range.mp hj
    unfold collectLayer
    dsimp only
    rw [← hl]
    refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) ?_
    clear ht hl
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      refine Nat.add_le_add (ih fun x hx => hb x (List.mem_cons_of_mem _ hx)) ?_
      apply le_trans _ (hb t (by simp))
      by_cases h : j < t.length
      · rw [List.getElem?_eq_getElem h]
        exact List.Sublist.length_le (List.sublist_flatten_of_mem (List.getElem_mem h))
      · simp [List.getElem?_eq_none (by omega : t.length ≤ j)]

end QLDPCEncoding.TableProgram
