import QLDPCEncoding.LayerStream
import QLDPCEncoding.ClassAccess

namespace QLDPCEncoding.AdditiveFFT.LayerStream
open FastLine.NumericRows

variable {K V W : Type}

theorem fetch_cost (e : W ↪ V) (j : ℕ) (ls : List (List (CNOT W))) :
    (fetch e j ls).work ≤ j+1+3*(fetch e j ls).value.length := by
  induction j generalizing ls with
  | zero => cases ls <;> simp [fetch]
  | succ j ih =>
    cases ls with
    | nil => simp [fetch]
    | cons l ls =>
      have := ih ls
      dsimp only [fetch]
      omega

variable {X : K → Type} (rows : ∀ i, List (List (CNOT (X i)))) (e : ∀ i, X i ↪ V)

theorem read_cost (ks : List K) (j : ℕ) :
    (read rows e ks j).work ≤ 1+ks.length*(j+2)+3*(read rows e ks j).value.length := by
  simp only [read,Counted.scan_work,Counted.scan_value]
  induction ks with
  | nil => simp
  | cons i ks ih =>
    have := fetch_cost (e i) j (rows i)
    simp only [List.map_cons,List.length_cons,List.sum_cons,List.flatten_cons,
      List.length_append,Nat.succ_mul ks.length,mul_add 3]
    omega

theorem output_cost (ks : List K) (d w : ℕ) :
    let z := stream rows e ks d w
    z.work ≤ (d+d*(ks.length*(d+2))+3*z.value.flatten.length)*recordPrice w := by
  have aux (js : List ℕ) (h : ∀ j ∈ js, j < d) :
      (js.map fun j => (read rows e ks j).work).sum ≤
      js.length+js.length*(ks.length*(d+2))+
        3*(js.map fun j => (read rows e ks j).value).flatten.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have h₁ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h₂ := Nat.mul_le_mul_left ks.length (Nat.add_le_add_right
        (h j (List.mem_cons_self ..)).le 2)
      have h₃ := read_cost rows e ks j
      simp only [List.map_cons,List.length_cons,List.sum_cons,List.flatten_cons,
        List.length_append,Nat.succ_mul js.length,mul_add 3]
      omega
  have h := aux (List.range d) fun _ hj => List.mem_range.mp hj
  rw [List.length_range] at h
  simp only [stream,Counted.scan_work,Counted.scan_value]
  exact Nat.mul_le_mul_right _ h

variable {n : ℕ} {T : Fin n → Type} (a : ∀ i, List (List (CNOT (T i))))

def classes (d w : ℕ) :=
  stream a (fun i => TableProgram.slot (W := T) i) (List.finRange n) d w

theorem classes_spec (d w : ℕ) :
    let z := classes a d w
    z.value = (readClasses a d).value ∧ z.work ≤
      (d+d*(n*(d+2))+3*(readClasses a d).value.flatten.length)*recordPrice w := by
  have he : (classes a d w).value = (readClasses a d).value :=
    (stream_value ..).trans (readClasses_spec a d).1.symm
  have hb := output_cost a (fun i => TableProgram.slot (W := T) i) (List.finRange n) d w
  change (classes a d w).work ≤
    (d+d*((List.finRange n).length*(d+2))+3*(classes a d w).value.flatten.length)*recordPrice w at hb
  rw [List.length_finRange,he] at hb
  exact ⟨he,hb⟩

end QLDPCEncoding.AdditiveFFT.LayerStream
