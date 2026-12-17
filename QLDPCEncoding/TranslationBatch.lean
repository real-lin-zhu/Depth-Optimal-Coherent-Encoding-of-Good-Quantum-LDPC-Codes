import QLDPCEncoding.ColumnCalls

namespace QLDPCEncoding.InverseListing

variable {I G : Type} [Group G] [DecidableEq I] {n : ℕ}
    (a : Arithmetic G) (order : Fin n ≃ I × G) (w : ℕ)

/-- A translation makes one sorted batch of requests to the previous column. -/
def translatedBits (v : Vector Bit n) (t : TranslationTerm I I G) := do
  let offsets := Vector.ofFn fun i => offset a t.shift (order i).2
  let keys := fun i : Fin n => ((0 : Fin 1),order.symm (t.source,offsets[i].value))
  let z ← gatherBits w #v[v] keys
  let y := z.getD (Vector.replicate n 0)
  (⟨Vector.ofFn (fun i : Fin n => if (order i).1 = t.destination then y[i] else 0),
    (offsets.toList.map Counted.work).sum+n*4⟩ : Counted _)

def translationBudget (w n b : ℕ) := gatherBudget w n n+(n*(2*b)+n*4)

theorem translatedBits_spec (v : Vector Bit n) (t : TranslationTerm I I G) :
    let z := translatedBits a order w v t
    (∀ i : Fin n, z.value[i] = if (order i).1 = t.destination then
      read order v (t.source,t.shift⁻¹*(order i).2) else 0) ∧
    z.work ≤ translationBudget w n a.limit := by
  let f := fun i : Fin n => offset a t.shift (order i).2
  let keys := fun i : Fin n => ((0 : Fin 1),order.symm (t.source,(Vector.ofFn f)[i].value))
  obtain ⟨hv,hw⟩ := gatherBits_spec w #v[v] keys
  rw [one_mul] at hw
  have hs := Counted.scan_work_le (List.finRange n) f (2*a.limit)
    (fun i _ => (offset_spec a _ _).2)
  rw [Counted.scan_work,List.length_finRange] at hs
  constructor
  · intro i
    change ((gatherBits w #v[v] keys).value.getD (Vector.replicate n 0) |>
      fun y => Vector.ofFn (fun j : Fin n => if (order j).1 = t.destination then y[j] else 0))[i] = _
    rw [hv]
    simp [keys,f,read,(offset_spec a _ _).1]
  · apply Nat.add_le_add hw
    apply Nat.add_le_add_right
    simpa [Vector.toList_ofFn,List.finRange,List.map_ofFn,f,Function.comp_def] using hs

def batchedRow (v : Vector Bit n) : List (TranslationTerm I I G) → Counted (Vector Bit n)
  | [] => ⟨Vector.replicate n 0,n⟩
  | t :: ts => do
    let x ← translatedBits a order w v t
    let y ← batchedRow v ts
    (⟨Vector.ofFn (fun i : Fin n => x[i]+y[i]),n⟩ : Counted _)

theorem batchedRow_spec (v : Vector Bit n) (ts : List (TranslationTerm I I G)) :
    let z := batchedRow a order w v ts
    z.value = (tabulate order fun p => cell (read order v) p ts).value ∧
    z.work ≤ n+ts.length*(translationBudget w n a.limit+n) := by
  induction ts with
  | nil =>
    constructor
    · apply Vector.ext
      intro i hi
      simp [batchedRow,tabulate,cell]
    · simp [batchedRow]
  | cons t ts ih =>
    obtain ⟨hv,hw⟩ := translatedBits_spec a order w v t
    simp only [batchedRow,Counted.bind_value,Counted.bind_work,ih.1,List.length_cons,Nat.succ_mul]
    constructor
    · apply Vector.ext
      intro i hi
      have he := hv ⟨i,hi⟩
      simp [tabulate,cell]
      exact he
    · have h := ih.2
      omega

theorem translationBudget_bound (n w b : ℕ) (hw : n+n ≤ 2^w) :
    translationBudget w n b ≤ n*(32*(w+1)^2+2*b+4) := by
  have hc := Nat.clog_le_of_le_pow hw
  unfold translationBudget gatherBudget BitListing.fetchBudget
  calc
    _ ≤ (n+n)*((10*w+10)*(w+1))+(n+n)*(6*w+6)+(n*(2*b)+n*4) := by gcongr
    _ ≤ _ := by ring_nf; omega

variable [DecidableEq G]

def batchedScan (ts : List (TranslationTerm I I G)) (j : I) : ℕ → Counted (Vector Bit n)
  | 0 => scan order ts j 0
  | k+1 => do
    let v ← batchedScan ts j k
    batchedRow a order w v ts

theorem batchedScan_spec (ts : List (TranslationTerm I I G)) (j : I) (k : ℕ) :
    let z := batchedScan a order w ts j k
    z.value = (scan order ts j k).value ∧
    z.work ≤ n+k*(n+ts.length*(translationBudget w n a.limit+n)) := by
  induction k with
  | zero => simp [batchedScan,scan_work]
  | succ k ih =>
    rw [batchedScan,scan]
    simp only [Counted.bind_value,Counted.bind_work,ih.1,Nat.succ_mul]
    rw [← Nat.add_assoc n (k * _) _]
    exact ⟨(batchedRow_spec _ _ _ _ _).1,Nat.add_le_add ih.2 (batchedRow_spec _ _ _ _ _).2⟩

variable {r : ℕ} (rows : Fin r ≃ I)
    (ts : List (TranslationTerm I I G))

def measuredColumns (m k : ℕ) :=
  let data := Vector.ofFn fun i => batchedScan a order (3*m+1) ts (rows i) k
  (⟨data.map Counted.value,(data.toList.map Counted.work).sum⟩ :
    Counted (Vector (Vector Bit n) r))

theorem measuredColumns_spec (m k : ℕ) :
    (measuredColumns a order rows ts m k).value = (columns order rows ts k).value ∧
    (measuredColumns a order rows ts m k).work ≤ r*(n+k*(n+ts.length*(translationBudget (3*m+1) n a.limit+n))) := by
  constructor
  · apply Vector.ext
    intro i hi
    simp [columns,measuredColumns,(batchedScan_spec a order (3*m+1) ts _ k).1]
  · have h := Counted.scan_work_le (List.finRange r)
      (fun i => batchedScan a order (3*m+1) ts (rows i) k) (n+k*(n+ts.length*(translationBudget (3*m+1) n a.limit+n)))
      (fun i _ => (batchedScan_spec _ _ _ _ _ _).2)
    rw [Counted.scan_work,List.length_finRange] at h
    simpa [measuredColumns,Vector.toList_ofFn,List.finRange,List.map_ofFn,Function.comp_def] using h

def periods (r q : ℕ) := 2^(Nat.log 2 (2*(r*q))+1)-1

theorem periods_le (r q : ℕ) (hr : 0 < r) (hq : 0 < q) : periods r q ≤ 4*r*q := by
  have h₁ := Nat.pow_log_le_self 2 (by positivity : 2*(r*q) ≠ 0)
  unfold periods
  rw [pow_succ]
  exact Nat.le_trans (Nat.sub_le _ _) ((Nat.mul_le_mul_right 2 h₁).trans_eq (by ring))

theorem measuredColumns_bound {q m : ℕ} (pr : 0 < r) (pq : 0 < q) (hr : r ≤ m) (hq : q ≤ m)
    (hn : n = r*(2^m*q)) :
    (measuredColumns a order rows ts m (periods r q)).work ≤
      n*(1+m)^3*(1+4*(1+ts.length*(32*(3*m+1+1)^2+2*a.limit+5))) := by
  have hw : n+n ≤ 2^(3*m+1) := by
    rw [pow_succ,mul_two]
    have h : m ≤ 2^m := Nat.lt_two_pow_self.le
    have h₀ : n ≤ 2^(3*m) := by
      rw [hn]
      exact (Nat.mul_le_mul (hr.trans h) (Nat.mul_le_mul_left _ (hq.trans h))).trans_eq
        (by rw [← pow_add,← pow_add]; ring_nf)
    exact Nat.add_le_add h₀ h₀
  have ht := translationBudget_bound n (3*m+1) a.limit hw
  apply (measuredColumns_spec a order rows ts m _).2.trans
  have hk : periods r q ≤ 4*m*m := (periods_le _ _ pr pq).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hq)
  calc
    _ ≤ r*(n+periods r q*(n+ts.length*(n*(32*(3*m+1+1)^2+2*a.limit+4)+n))) := by gcongr
    _ = r*(n*(1+periods r q*(1+ts.length*(32*(3*m+1+1)^2+2*a.limit+5)))) := by ring
    _ ≤ m*(n*(1+4*m*m*(1+ts.length*(32*(3*m+1+1)^2+2*a.limit+5)))) := by gcongr
    _ ≤ _ := by
      generalize 1+ts.length*(32*(3*m+1+1)^2+2*a.limit+5) = z
      ring_nf
      omega

end QLDPCEncoding.InverseListing
