import QLDPCEncoding.TaskLanes

namespace QLDPCEncoding.AdditiveFFT.TaskTape
variable {X : Type} {m L d k : ℕ} (v : Fin (10*L) ≃ X)

/-- Scan the rows of the degree class once. Their marks provide the
multiplicity used by the block counter and residual copies. -/
def classRun (m d k i : ℕ) : Counted (List Record) :=
  let r := countedDegree v i
  let rows := r.value.1.map fun _ => ()
  let a := lanes (marks m) (strip (marks (10*L)) (marks d)) (marks k) (marks i) rows
  ⟨a.value,r.work+2*a.work+8*(1+m+d+k+i+10*L+rows.length)⟩

theorem classRun_spec (m d k i : ℕ) :
    (classRun v m d k i).value.map decode =
      degreeCodes m (d-10*L) k i ((10*L).choose i) := by
  simp only [classRun,lanes_spec,marks_length,strip_length,List.length_map,
    countedDegree,(degreeScan_spec v i).1,degreeLength]

theorem classRun_work (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (hL : 1 ≤ L) (hLm : L ≤ m) (hd : d ≤ m) (hk : k ≤ m) (i : ℕ) (hi : i ≤ k) :
    (classRun v m d k i).work ≤ m^35 := by
  have ht := sectionDimension hm hl
  have hz := Nat.choose_le_two_pow (10*L) i
  rw [pow_succ] at ht
  obtain ⟨he,_,hb⟩ := countedDegree_spec v i (by omega)
  let rows := (countedDegree v i).value.1.map fun _ => ()
  have hr : rows.length+1 ≤ m^22 := by
    simp only [rows,List.length_map,he,degreeLength]
    omega
  have ha := lanes_work (marks m) (strip (marks (10*L)) (marks d)) (marks k) (marks i) rows
    (by simpa) (by rw [strip_length,marks_length,marks_length,marks_length]; omega)
    (by simpa) (by simp; omega) (by simpa)
  rw [marks_length] at ha
  have hc : (countedDegree v i).work ≤ m^33 := hb.trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (10*L))).trans (degreeBudget_le hm hl hLm))
  have hw : 8*(1+m+d+k+i+10*L+rows.length) ≤ 128*m^22 := by
    have hx : m ≤ m^22 := Nat.le_self_pow (by decide) m
    omega
  have hw' : 128*m^22 ≤ m^33 := calc
    _ ≤ m^11*m^22 := Nat.mul_le_mul_right _
      ((show 128 ≤ 4^11 by decide).trans (Nat.pow_le_pow_left hm _))
    _ = _ := (pow_add m 11 22).symm
  apply (Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left 2 ha)) (hw.trans hw')).trans
  rw [show 35 = 2+33 by decide,pow_add]
  have hh := Nat.mul_le_mul_right (m^33) ((by decide : 4 ≤ 4^2).trans (Nat.pow_le_pow_left hm _))
  omega

def run (m d k : ℕ) : Counted (List Record) :=
  let is := List.finRange (min (10*L) k+1)
  let z := Counted.scan is fun i => classRun v m d k i.val
  ⟨z.value.flatten,z.work+8*(1+m+d+k+10*L)^2⟩

theorem run_eq (m d k : ℕ) :
    (run v m d k).value.map decode = nodeSchedule m L d k := by
  rw [nodeRows]
  simp only [run,Counted.scan_value,List.map_flatten,List.map_map,Function.comp_def,
    classRun_spec,List.flatMap_def]

theorem run_work (hm : 4 ≤ m) (hl : L = Nat.clog 2 (m+2))
    (hL : 1 ≤ L) (hLm : L ≤ m) (hd : d ≤ m) (hk : k ≤ m) :
    (run v m d k).work ≤ m^40 := by
  have ht := Counted.scan_work_le (List.finRange (min (10*L) k+1))
    (fun i => classRun v m d k i.val) (m^35)
    (fun i _ => classRun_work v hm hl hL hLm hd hk i.val (by omega))
  rw [List.length_finRange] at ht
  have hc : 1+m+d+k+10*L ≤ m^3 := by
    have hh := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm 2)
    rw [pow_succ]; omega
  have hw : 8*(1+m+d+k+10*L)^2 ≤ m^38 := calc
    _ ≤ m^2*(m^3)^2 := Nat.mul_le_mul
      ((by decide : 8 ≤ 4^2).trans (Nat.pow_le_pow_left hm _)) (Nat.pow_le_pow_left hc _)
    _ ≤ _ := by rw [← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have ha : (min (10*L) k+1)*m^35 ≤ m^38 :=
    (Nat.mul_le_mul_right _ (show min (10*L) k+1 ≤ m^3 by omega)).trans_eq (pow_add m 3 35).symm
  apply (Nat.add_le_add (ht.trans ha) hw).trans
  rw [← two_mul,show 40 = 2+38 by decide,pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 4^2).trans (Nat.pow_le_pow_left hm _))

end QLDPCEncoding.AdditiveFFT.TaskTape
