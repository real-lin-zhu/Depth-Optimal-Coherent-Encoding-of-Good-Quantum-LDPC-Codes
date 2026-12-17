import QLDPCEncoding.BatchMaterialization
import QLDPCEncoding.OrderedSitesRank

namespace QLDPCEncoding.TailEvaluation
open AdditiveFFT TableProgram
variable {I R : Type} [DecidableEq I] [Fintype R] [DecidableEq R]
    (E : Finset (Finset I)) (o : VisitOrder E) (r : Fin (Fintype.card R) ≃ R)
    (M : E → Matrix R R Bit) {p : ℕ} (hp : Fintype.card R ≤ 2^p)

set_option synthInstance.maxSize 8192

def binarySiteCost (n p : ℕ) := 2*(n*n)+(n*n)*(p+p+4)+siteCost n p

def binarySite (s : E) :
    Counted (TableProgram (AdditionWires R R (RowMap.Scratch R R (Fin p) (Fin p)))) :=
  ⟨⟨RowMap.binaryLayers r hp (M s),by
    obtain ⟨A,_,_,he⟩ := RowMap.binaryLayers_spec r hp (M s)
    rw [← he]
    exact A.valid⟩,binarySiteCost (Fintype.card R) p⟩

/-- Assemble each channel matrix once, including the zero link candidates. -/
def cachedSites :=
  let ls := materialize (binarySite E r M hp) o.items (12*p+12)
  let b := CleanAddition.tableLayout (X := fun _ : E => R) (Y := fun _ => R)
    (V := fun _ => RowMap.Scratch R R (Fin p) (Fin p))
  let e := siteLayout (R := R) E
  (⟨CNOT.embedLayers (e.sumCongr (e.sumCongr (Equiv.refl (SiteWork E R p)))).toEmbedding
    (CNOT.embedLayers b.toEmbedding ls.value),
    ls.work + 2*(ls.value.length+ls.value.flatten.length)⟩ : Counted _)

theorem cachedSites_eq : (cachedSites E o r M hp).value = siteLayers E o r M hp := by
  unfold cachedSites
  dsimp only
  rw [materialize_eq _ _ o.unique]
  rfl

def sitesBudget (a n p : ℕ) :=
  let g := siteCost n p
  let h := 12*p+12
  a*(binarySiteCost n p+1+h+g)+h*(1+a*(h+2)+a*g)+2*(h+a*g)

theorem cachedSites_work :
    (cachedSites E o r M hp).work ≤ sitesBudget E.card (Fintype.card R) p := by
  let f := binarySite E r M hp
  let ls := materialize f o.items (12*p+12)
  have hb (s : E) : (f s).value.depth = 12*p+12 ∧
      (f s).value.gates ≤ siteCost (Fintype.card R) p := by
    obtain ⟨A,hd,hg,he⟩ := RowMap.binaryLayers_spec r hp (M s)
    rw [he] at hd hg
    exact ⟨hd,hg⟩
  have hw := materialize_work f o.items (12*p+12) (binarySiteCost (Fintype.card R) p)
    (siteCost (Fintype.card R) p) (fun _ _ => le_rfl)
    (fun s _ => (hb s).1.le) (fun s _ => (hb s).2)
  rw [show o.items.length = E.card from (WireOrder.labels o).length.trans (Fintype.card_coe _)] at hw
  obtain ⟨A,hd,hg,_,he⟩ := siteCircuit E (fun i => (M i).mulVecLin) o r M (fun _ => rfl) p hp
  rw [he,← cachedSites_eq] at hd hg
  simp only [cachedSites,CNOT.embedLayers_gateCount,CNOT.embedLayers_depth] at hd hg
  exact Nat.add_le_add hw (Nat.mul_le_mul_left _ (Nat.add_le_add hd.le hg))

theorem sitesBudget_mono {a b : ℕ} (hab : a ≤ b) (n p : ℕ) :
    sitesBudget a n p ≤ sitesBudget b n p := by
  unfold sitesBudget
  dsimp only
  gcongr

set_option maxHeartbeats 1000000 in
theorem sitesBudget_le (m n : ℕ) (hn : n ≤ (1+m)^3) :
    sitesBudget (2^m) n (Nat.clog 2 n) ≤ 2^m*(100000*(1+m)^8) := by
  let p := Nat.clog 2 n
  have hp : p ≤ 3*m := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm, pow_mul]
    exact hn.trans (Nat.pow_le_pow_left (by rw [add_comm]; exact Nat.lt_two_pow_self) _)
  have he : 2^p ≤ 2*(1+m)^3 := by
    by_cases hz : p = 0
    · rw [hz,pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hx : 2^(p-1) < n := Nat.pow_lt_of_lt_clog (show p-1 < p by omega)
    rw [show p = p-1+1 by omega,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (hx.le.trans hn)
  let g := siteCost n p
  let h := 12*p+12
  let b := binarySiteCost n p
  have hx : 1 ≤ 2^m := Nat.one_le_two_pow
  apply le_trans (b := 2^m*(b+1+h+g+h*(1+(h+2)+g)+2*(h+g)))
  · change 2^m*(b+1+h+g)+h*(1+2^m*(h+2)+2^m*g)+2*(h+2^m*g) ≤ _
    calc
      _ ≤ 2^m*(b+1+h+g)+h*(2^m+2^m*(h+2)+2^m*g)+2*(2^m*h+2^m*g) := by
        have : h ≤ 2^m*h := Nat.le_mul_of_pos_left _ hx
        gcongr
      _ = _ := by ring
  apply Nat.mul_le_mul_left
  unfold b binarySiteCost g siteCost RowMap.copyCost h
  generalize 2^p = z at *
  let B := fun t u z : ℕ =>
      let g := 2*(t*(2*(u*z)+1))+2*(t*t)+4*(t*(2*(u*z)+1))+2*(t*z)+2*t
      let h := 12*u+12
      (2*(t*t)+(t*t)*(u+u+4)+g)+1+h+g+h*(1+(h+2)+g)+2*(h+g)
  apply le_trans (b := B ((1+m)^3) (3*m) (2*(1+m)^3))
  · unfold B
    dsimp only
    gcongr
  · unfold B
    dsimp only
    ring_nf
    omega

end QLDPCEncoding.TailEvaluation
