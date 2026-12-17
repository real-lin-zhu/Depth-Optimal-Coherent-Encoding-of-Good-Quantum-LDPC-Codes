import QLDPCEncoding.PassCosts
import QLDPCEncoding.RecordPrice

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open FastLine.NumericRows
variable {K W V : Type}

/-- Each list step consumes one layer header. On a hit, map just the
selected layer. Misses at the end of a short child are permitted. -/
def fetch (e : W ↪ V) : ℕ → List (List (CNOT W)) → Counted (List (CNOT V))
  | _,[] => ⟨[],1⟩
  | 0,l::_ => ⟨l.map (CNOT.embed e),1+3*l.length⟩
  | j+1,_::ls =>
    let z := fetch e j ls
    ⟨z.value,z.work+1⟩

theorem fetch_spec (e : W ↪ V) (j : ℕ) (ls : List (List (CNOT W))) :
    (fetch e j ls).value = ((ls[j]?).getD []).map (CNOT.embed e) ∧
    (fetch e j ls).work ≤ ls.length+1+3*((ls[j]?).getD []).length := by
  induction j generalizing ls with
  | zero => cases ls <;> simp [fetch] <;> omega
  | succ j ih =>
    cases ls with
    | nil => simp [fetch]
    | cons l ls =>
      obtain ⟨he,hb⟩ := ih ls
      simp only [fetch,List.getElem?_cons_succ,List.length_cons,he]
      exact ⟨trivial,by omega⟩

theorem visits (ls : List (List (CNOT W))) (d : ℕ) :
    ((List.range d).map (fun j => ((ls[j]?).getD []).length)).sum ≤ ls.flatten.length := by
  induction d generalizing ls with
  | zero => simp
  | succ d ih =>
    cases ls with
    | nil => simp
    | cons l ls =>
      simp only [List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
        List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,List.sum_cons,
        List.flatten_cons,List.length_append]
      exact Nat.add_le_add_left (ih ls) _

variable {X : K → Type} (rows : ∀ i, List (List (CNOT (X i)))) (e : ∀ i, X i ↪ V)

def read (ks : List K) (j : ℕ) :=
  let r := Counted.scan ks fun i => fetch (e i) j (rows i)
  (⟨r.value.flatten,1+ks.length+r.work⟩ : Counted _)

def stream (ks : List K) (d w : ℕ) :=
  let r := Counted.scan (List.range d) (read rows e ks)
  (⟨r.value,r.work*recordPrice w⟩ : Counted _)

theorem stream_value (ks : List K) (d w : ℕ) :
    (stream rows e ks d w).value = (List.range d).map fun j =>
      ks.flatMap fun i => (if h : j < (rows i).length then (rows i)[j] else []).map
        (CNOT.embed (e i)) := by
  simp only [stream,read,Counted.scan_value,(fetch_spec _ _ _).1]
  apply List.map_congr_left
  intro j _
  apply List.flatMap_congr
  intro i _
  by_cases h : j < (rows i).length
  · rw [List.getElem?_eq_getElem h,dif_pos h]; rfl
  · rw [List.getElem?_eq_none (by omega),dif_neg h]; rfl

def quota (d : ℕ) (ls : List (List (CNOT W))) :=
  layerReads d ls.length + 3*ls.flatten.length

theorem fetch_sum (e : W ↪ V) (ls : List (List (CNOT W))) (d : ℕ) :
    ((List.range d).map fun j => 1+(fetch e j ls).work).sum ≤ quota d ls := by
  have aux (js : List ℕ) :
      (js.map fun j => 1+(fetch e j ls).work).sum ≤
      js.length*(ls.length+2)+3*(js.map fun j => ((ls[j]?).getD []).length).sum := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have := (fetch_spec e j ls).2
      simp only [List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul js.length,mul_add 3]
      omega
  apply (aux (List.range d)).trans
  rw [List.length_range]
  unfold quota layerReads
  exact Nat.add_le_add (by nlinarith) (Nat.mul_le_mul_left _ (visits ls d))

theorem stream_work (ks : List K) (d w : ℕ) :
    (stream rows e ks d w).work ≤
      (d+(ks.map fun i => quota d (rows i)).sum)*recordPrice w := by
  simp only [stream,read,Counted.scan_work]
  apply Nat.mul_le_mul_right
  induction ks with
  | nil => simp
  | cons i ks ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    have he (js : List ℕ) :
        (js.map fun j => 1+(ks.length+1)+((fetch (e i) j (rows i)).work+
          (ks.map fun a => (fetch (e a) j (rows a)).work).sum)).sum =
        (js.map fun j => 1+(fetch (e i) j (rows i)).work).sum +
        (js.map fun j => 1+ks.length+(ks.map fun a => (fetch (e a) j (rows a)).work).sum).sum := by
      induction js with
      | nil => rfl
      | cons j js ha => simp only [List.map_cons,List.sum_cons]; omega
    rw [he]
    have := fetch_sum (e i) (rows i) d
    omega

variable {Y U : K → Type} (o : VisitOrder K) (ps : ∀ i, Pass (X i) (Y i) (U i))

def weave (d w : ℕ) :=
  let f := (Forward.layout (X := X) (U := U)).toEmbedding
  let g : (Σ i, Y i) ↪ (Σ i, X i ⊕ U i) :=
    ⟨fun y => ⟨y.1,(ps y.1).output y.2⟩, by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      obtain ⟨rfl,hb⟩ := Sigma.mk.inj h
      exact congrArg (Sigma.mk i) ((ps i).output.injective (eq_of_heq hb))⟩
  let z := stream (fun i => (ps i).layers) (fun i => (TableProgram.slot i).trans f) o.items d w
  (⟨⟨z.value,g.trans f⟩,z.work⟩ : Counted (Pass (Σ i, X i) (Σ i, Y i) (Σ i, U i)))

theorem weave_eq (d w : ℕ) :
    (weave o ps d w).value = Pass.parallel o ps d := by
  simp only [weave,stream_value,Pass.parallel,CNOT.embedLayers,List.map_map,Function.comp_def,
    List.map_flatMap]
  rfl

theorem weave_work (d w : ℕ) :
    (weave o ps d w).work ≤
      (d+(o.items.map fun i => quota d (ps i).layers).sum)*recordPrice w :=
  stream_work _ _ _ _ _

end QLDPCEncoding.AdditiveFFT.LayerStream
