import QLDPCEncoding.BatchUnion
import QLDPCEncoding.OrderedFamily
import QLDPCEncoding.PlacementBudget

namespace QLDPCEncoding.AdditiveFFT.EvalTree
noncomputable section
open Finset TailEvaluation
variable {m L B q : ℕ} {D : ℝ} {K : Type} [Fintype K] [DecidableEq K]
  {t : K → Task} {n : K → ℕ} (trees : ∀ i, EvalTree m L D (t i) (n i))

omit [Fintype K] in
theorem rowSum {A : Type} [AddCommMonoid A] {l : List K} (h : l.Nodup) (f : K → A) :
    ∑ i ∈ l.toFinset, f i = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using hi),ih hl,List.map_cons,List.sum_cons]

theorem visitAll (o : VisitOrder K) : o.items.toFinset = univ := by
  ext i
  simp [o.all]

theorem visitLength (o : VisitOrder K) : o.items.length = Fintype.card K := by
  rw [← List.toFinset_card_of_nodup o.unique,visitAll,card_univ]

def batches (o : VisitOrder K) (t : K → Task) (cap : ℝ) :=
  pack (fun i => ((t i).volume : ℝ)) cap o.items

abbrev BatchMemory := TableStep.Memory (fun i => (trees i).boundary.dst.carrier)
  (fun i => (t i).Out)

def rowPlacement (q depth : ℕ) (l : List K) (p : TableStep (BatchMemory trees) (Fin (3*q))) :=
  p.program.depth = 2*depth+1 ∧
  ∃ ks : List l.toFinset, ks.map Subtype.val = l ∧
    PlacedBatch (fun i : l.toFinset => trees i.val) q ks
      (TableStep.includeRows (X := fun i => (trees i).boundary.dst.carrier)
        (Y := fun i => (t i).Out) l) p ∧
    p.program.gates = (l.map fun i => 2*(trees i).recombination + (t i).volume).sum

def IntervalPlacement (q depth : ℕ) (bs : List (List K))
    (A : CleanAddition (batchMap trees) (Fin (3*q))) : Prop :=
  ∃ layers, TableStep.Trace (rowPlacement trees q depth) bs layers ∧
    A.layers = CNOT.embedLayers (Equiv.sumAssoc (Sources trees) (FamilyOut t)
      (Fin (3*q))).toEmbedding layers

/-- The packed interval reuses a single 3q-bit pool. Each internal
combine is counted twice and each root output is copied once. -/
theorem packed (o : VisitOrder K) (hδ : 0 < D/(16*m))
    (small : ∀ i, 2*((t i).volume : ℝ) ≤ D/(16*m)*q) (hn : ∀ i, n i ≤ B) :
    ∃ A : CleanAddition (batchMap trees) (Fin (3*q)),
      A.layers.flatten.length = 2*(∑ i, (trees i).recombination) + ∑ i, (t i).volume ∧
      A.layers.length = (batches o t (D/(16*m)*q)).length * (2*(B*combineDepth L)+1) ∧
      IntervalPlacement trees q (B*combineDepth L) (batches o t (D/(16*m)*q)) A := by
  let w := fun i => ((t i).volume : ℝ)
  let cap := D/(16*m)*q
  let bs := batches o t cap
  let g := fun i => 2*(trees i).recombination + (t i).volume
  let T := fun i => (trees i).boundary.up
  have he : bs.flatten = o.items := pack_flatten w cap _
  have hf : ∀ l ∈ bs, mass w l ≤ cap := by
    have h : Fits w cap bs := pack_fits w cap (by unfold cap; positivity) _ (fun i _ => small i)
    generalize bs = xs at h ⊢
    cases xs with
    | nil => simp
    | cons l ls =>
      rw [Fits] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact h.1
      · exact (h.2 b hb).2
  have ha : bs.flatten.Nodup := by rw [he]; exact o.unique
  have build (l : List K) (hl : l ∈ bs) (hd : l.Nodup) :
      ∃ p : TableStep (TableStep.Memory (fun i => (trees i).boundary.dst.carrier)
        (fun i => (t i).Out)) (Fin (3*q)), TableStep.updates T l p ∧
        p.program.gates = (l.map g).sum ∧ p.program.depth = 2*(B*combineDepth L)+1 ∧
        rowPlacement trees q (B*combineDepth L) l p := by
    have hm : ∑ i : l.toFinset, w i ≤ cap := by
      rw [← sum_subtype l.toFinset (fun _ => Iff.rfl) w,rowSum hd]
      exact hf l hl
    let ks : List l.toFinset := l.attachWith (fun i => i ∈ l.toFinset)
      (fun _ h => List.mem_toFinset.mpr h)
    have he : ks.map Subtype.val = l := by simp [ks]
    have hk : ks.Nodup := List.Nodup.of_map Subtype.val (he.symm ▸ hd)
    have ha : ∀ i, i ∈ ks := by
      intro i
      have hi := List.mem_toFinset.mp i.property
      obtain ⟨j,hj,hij⟩ := List.mem_map.mp (show i.val ∈ ks.map Subtype.val by rwa [he])
      exact (Subtype.ext hij : j = i) ▸ hj
    obtain ⟨p,hp,gp,dp,cp⟩ := batchStep (fun i : l.toFinset => trees i.val) ks hk ha
      (TableStep.includeRows (X := fun i => (trees i).boundary.dst.carrier) (Y := fun i => (t i).Out) l) hδ (q := q) hm (fun i => hn i)
    have cost : p.program.gates = (l.map g).sum := by
      have hx : ∑ i ∈ l.toFinset, g i = ∑ i : l.toFinset, g i :=
        sum_subtype l.toFinset (fun _ => Iff.rfl) g
      rw [gp,← rowSum hd,hx]
      simp only [g,sum_add_distrib,mul_sum]
    exact ⟨p,TableStep.updatesOfWrite T l p hp,cost,dp,dp,ks,he,cp,cost⟩
  obtain ⟨p,hp,gp,dp,cp⟩ := TableStep.collect T (rowPlacement trees q (B*combineDepth L)) g _ bs ha build
  obtain ⟨A,ga,da,ca⟩ := TableStep.publish T p bs.flatten (by rw [he]; exact o.all) hp
  refine ⟨A,?_,da.trans dp,p.program.layers,cp,ca⟩
  rw [ga,gp,← rowSum ha,he,visitAll]
  simp [g,sum_add_distrib,mul_sum]

end
end QLDPCEncoding.AdditiveFFT.EvalTree
