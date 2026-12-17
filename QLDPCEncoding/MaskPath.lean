import QLDPCEncoding.IndexedSweep

namespace QLDPCEncoding.TailEvaluation
open TailProjection AdditiveFFT
variable {I : Type} [Fintype I] [DecidableEq I] (v : Fin (Fintype.card I) ≃ I)

/-- Scan the variables in order. The inverted path is the address in the
coefficient table. The direct path is the address in a rank table. -/
def maskPath (s : Finset I) (invert : Bool) : Counted (List Bool) :=
  let m := Fintype.card I
  ⟨(List.finRange m).map (fun i => invert ^^ decide (v i ∈ s)),m*(m+3)+1⟩

theorem maskPath_spec (s : Finset I) (invert : Bool) :
    (maskPath v s invert).value =
      digits (Fintype.card I) (maskIndex v (if invert then sᶜ else s)).val := by
  let m := Fintype.card I
  let a := if invert then sᶜ else s
  let j := maskIndex v a
  apply List.ext_getElem
  · simp [maskPath,BitStore.width]
  intro i hi hj
  have hl : i < m := by simpa [m,maskPath] using hi
  let k : Fin m := ⟨i,hl⟩
  have hb : v k ∈ a ↔ j.val / 2^i % 2 = 1 := by
    have h : a = v.finsetCongr (RowMap.slot (Equiv.refl _) (le_refl _) j) :=
      ((maskIndex v).symm_apply_apply a).symm
    rw [h]
    have hu : v k ∈ v.finsetCongr (RowMap.slot (Equiv.refl _) (le_refl _) j) ↔
        k ∈ RowMap.slot (Equiv.refl _) (le_refl _) j := by simp
    rw [hu]
    change k ∈ Finset.univ.filter (fun e => finFunctionFinEquiv.symm j e = (1 : Fin 2)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
    rfl
  have hd := digit_at hl j.val
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at hd
  rw [hd]
  simp only [← hb]
  change ((List.finRange m).map (fun t => invert ^^ decide (v t ∈ s)))[i] = decide (v k ∈ a)
  cases invert <;> simp [a,k]

/-- Only channel headers are scanned. Each entry points to a bit tree. -/
def chooseAt {X : Type} (xs : List X) (i : ℕ) : Counted (Option X) :=
  ⟨xs[i]?,2*(i+1)⟩

def channelBudget (m d : ℕ) := 16*(1+m+d)^2

abbrev ChannelRows := List (List (Option BitStore))

def channelRead (xs : ChannelRows) (i j : ℕ) (s : Finset I) (invert : Bool) :
    Counted Bit := do
  let ks ← maskPath v s invert
  let row ← chooseAt xs i
  let entry ← chooseAt (row.getD []) j
  ((entry.join).getD .zero).read ks

def headers {d : ℕ} (a : Vector (Vector (Option BitStore) d) d) : ChannelRows :=
  a.toList.map Vector.toList

theorem channelRead_spec {d : ℕ} (a : Vector (Vector (Option BitStore) d) d)
    (i j : Fin d) (s : Finset I) (invert : Bool) :
    let z := channelRead v (headers a) i.val j.val s invert
    let m := Fintype.card I
    z.value = ((a[i.val][j.val]).map (fun t => t.get m
      (maskIndex v (if invert then sᶜ else s)).val)).getD 0 ∧ z.work ≤ channelBudget m d := by
  intro z m
  have he : (headers a)[i.val]? = some a[i.val].toList := by
    rw [List.getElem?_eq_getElem (by simp [headers])]
    simp [headers]
  have hj : a[i.val].toList[j.val]? = some a[i.val][j.val] := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  constructor
  · simp only [z,channelRead,Counted.bind_value,chooseAt,he,hj,Option.getD_some,Option.join_some,
      maskPath_spec]
    cases a[i.val][j.val] with
    | some t => rfl
    | none =>
      change (BitStore.zero.read _).value = 0
      generalize digits _ _ = ks
      induction ks with
      | nil => rfl
      | cons b ks ih => exact ih
  · simp only [z,channelRead,Counted.bind_work,chooseAt,BitStore.read_work,maskPath,
      List.length_map,List.length_finRange]
    unfold channelBudget m
    nlinarith [i.isLt,j.isLt]

/-- One lookup for every possible entry of each transformed rank block,
then one per candidate link on each of the two supports. Include the two
header tables, with the coefficient table no larger than the rank table. -/
def channelCharge (m d : ℕ) :=
  3*(2^m*d*d)*channelBudget m d + 2*(1+d+d*d)

theorem channelCharge_covers {m a d l h : ℕ} (ha : a ≤ d) (hl : l ≤ 2^m) (hh : h ≤ 2^m) :
    2^m*d*d*channelBudget m a + (l*d*d+h*d*d)*channelBudget m d +
      (1+a+a*a)+(1+d+d*d) ≤ channelCharge m d := by
  have hc : channelBudget m a ≤ channelBudget m d := by unfold channelBudget; gcongr
  calc
    _ ≤ 2^m*d*d*channelBudget m d + (2^m*d*d+2^m*d*d)*channelBudget m d +
          (1+d+d*d)+(1+d+d*d) := by gcongr
    _ = _ := by unfold channelCharge; ring

theorem channelCharge_le {m d : ℕ} (hd : d ≤ (1+m)^3) :
    channelCharge m d ≤ 2^m*(1+m)^12*206 := by
  let a := 1+m
  have ha : 1 ≤ a := Nat.le_add_right _ _
  have hp : 1 ≤ 2^m := Nat.one_le_two_pow
  have he : 1+m+d ≤ 2*a^3 := by
    have : a ≤ a^3 := Nat.le_self_pow (by decide) a
    change d ≤ a^3 at hd
    change a+d ≤ _
    omega
  have hf : 1+d+d*d ≤ 3*a^12 := by
    have hx := hd.trans (Nat.pow_le_pow_right ha (by decide : 3 ≤ 12))
    have hy : d*d ≤ a^12 := (Nat.mul_le_mul hd hd).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right ha (by decide))
    have hz : 1 ≤ a^12 := Nat.one_le_pow _ _ ha
    change d ≤ a^12 at hx
    omega
  unfold channelCharge channelBudget
  calc
    _ ≤ 3*(2^m*a^3*a^3)*(16*(2*a^3)^2)+2*(2^m*(3*a^12)) := by
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hd))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)))
        (Nat.mul_le_mul_left _ (hf.trans (Nat.le_mul_of_pos_left _ hp)))
    _ ≤ _ := by unfold a; ring_nf; omega

end QLDPCEncoding.TailEvaluation
