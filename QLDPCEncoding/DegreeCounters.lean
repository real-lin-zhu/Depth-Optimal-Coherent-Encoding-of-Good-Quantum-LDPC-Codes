import QLDPCEncoding.DegreeScan
import QLDPCEncoding.NodeProgram

namespace QLDPCEncoding.AdditiveFFT
open FastLine TailEvaluation

/-- Increment the header as each selected row is emitted. -/
def countRows {X : Type} : List X → List Bool → Counted (List Bool)
  | [],bs => ⟨bs,1⟩
  | _::xs,bs =>
    let t := increment bs
    let z := countRows xs t.value
    ⟨z.value,t.work+2+z.work⟩

theorem countRows_spec {X : Type} (xs : List X) (w n : ℕ) :
    let t := countRows xs (digits w n)
    t.value = digits w (n+xs.length) ∧ t.work ≤ 1+xs.length*(2*w+3) := by
  induction xs generalizing n with
  | nil => simp [countRows]
  | cons x xs ih =>
    obtain ⟨he,hb⟩ := increment_spec w n
    obtain ⟨hv,hc⟩ := ih (n+1)
    simp only [countRows,he,hv,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨by congr 1; omega,by omega⟩

variable {P : Type} {p : ℕ} (e : Fin p ≃ P)

theorem degreeLength (i : ℕ) : (degreeRows e i).length = p.choose i := by
  let _ := Fintype.ofEquiv _ e
  let _ := Function.Injective.decidableEq e.symm.injective
  have h := Fintype.card_congr (degreeOrder e i)
  rw [Fintype.card_fin,Fintype.card_finset_len,← Fintype.card_congr e,Fintype.card_fin] at h
  exact h

def countedDegree (i : ℕ) :=
  let z := degreeScan e i
  let c := countRows z.value (digits (p+1) 0)
  (⟨(z.value,c.value),z.work+c.work+p+1⟩ : Counted _)

theorem countedDegree_spec (i : ℕ) (hp : 1 ≤ p) :
    let z := countedDegree e i
    z.value = (degreeRows e i,digits (p+1) (p.choose i)) ∧
    p.choose i < 2^(p+1) ∧ z.work ≤ (1+2^p)*(12*(p+1)^2) := by
  have hi : p.choose i ≤ 2^p := Nat.choose_le_two_pow p i
  have he := (degreeScan_spec e i).1
  obtain ⟨hv,hc⟩ := countRows_spec (degreeScan e i).value (p+1) 0
  have hl := (congrArg List.length he).trans (degreeLength e i)
  rw [hl,zero_add] at hv
  rw [hl] at hc
  have hpow : 1 ≤ 2^p := Nat.one_le_two_pow
  refine ⟨Prod.ext he hv,by rw [pow_succ]; omega,?_⟩
  have ht := Counted.scan_work_le (bitMasks p).value (Suffix.maskFromBits p)
    (p*(p+1)+2*p+2) (fun _ _ => le_rfl)
  rw [show (bitMasks p).value.length = 2^p by rw [(bitMasks_spec p).1]; simp] at ht
  have hb := (bitMasks_spec p).2
  change cutoffCost p + _ + p + 1 ≤ _
  unfold cutoffCost maskScan
  rw [Counted.bind_work]
  apply (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb ht) _) hc) _) _).trans
  have hh := Nat.mul_le_mul_right (2*(p+1)+3) hi
  have hu := Nat.mul_le_mul_left (2^p) hp
  nlinarith [Nat.zero_le (2^p*p^2)]

def headerRows (i : ℕ) :=
  let z := countedDegree e i
  (⟨(z.value.1.map Subtype.val,z.value.2),z.work⟩ : Counted _)

def headers (k : ℕ) :=
  Counted.scan (List.finRange (min p k+1)) fun i => headerRows e i.val

def scheduleFromHeaders (m d k : ℕ) :=
  let is := List.finRange (min p k+1)
  (is.zip (headers e k).value).flatMap fun r =>
    degreeCodes m (d-p) k r.1.val r.2.1.length

/-- One table per node. The symbolic length used by the task description
is represented by its binary header, with no division required. -/
def DegreeSchedule (L : ℕ) : Prop :=
  ∀ (X : Type) (v : Fin (10*L) ≃ X) (m d k : ℕ),
    (headers v k).work ≤ degreeBudget L ∧
    (headers v k).value = (List.finRange (min (10*L) k+1)).map (fun i =>
      ((degreeRows v i.val).map Subtype.val,digits (10*L+1) ((10*L).choose i.val))) ∧
    (∀ i, (10*L).choose i < 2^(10*L+1)) ∧
    scheduleFromHeaders v m d k = nodeSchedule m L d k

theorem degreeSchedule_spec {L : ℕ} (hl : 1 ≤ L) : DegreeSchedule L := by
  intro X v m d k
  have hp : 1 ≤ 10*L := by omega
  let is := List.finRange (min (10*L) k+1)
  have hv : (headers v k).value = is.map (fun i =>
      ((degreeRows v i.val).map Subtype.val,digits (10*L+1) ((10*L).choose i.val))) := by
    rw [headers,Counted.scan_value]
    apply List.map_congr_left
    intro i _
    simp only [headerRows,(countedDegree_spec v i.val hp).1]
  refine ⟨?_,hv,fun i => (countedDegree_spec v i hp).2.1,?_⟩
  · apply le_trans (Counted.scan_work_le is (fun i => headerRows v i.val)
      _ (fun i _ => (countedDegree_spec v i.val hp).2.2))
    unfold degreeBudget is
    rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left _ _))
  · unfold scheduleFromHeaders
    rw [hv,nodeRows]
    dsimp only [is]
    generalize List.finRange (min (10*L) k+1) = js
    induction js with
    | nil => rfl
    | cons i js ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.flatMap_cons,List.length_map,
        degreeLength,ih]

end QLDPCEncoding.AdditiveFFT
