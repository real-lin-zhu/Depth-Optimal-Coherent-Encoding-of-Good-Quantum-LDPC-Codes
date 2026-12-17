import QLDPCEncoding.PhysicalBranches

namespace QLDPCEncoding.FastLine
noncomputable section
open Finset TailProjection TailEvaluation

def lowSet (m z : ℕ) := univ.filter (fun s : Finset (Fin m) => s.card < (m-z+1)/2)
def highSet (m z : ℕ) := univ.filter (fun s : Finset (Fin m) => (m-z+1)/2 + z ≤ s.card)

theorem tails (m z : ℕ) (hz : z ≤ m) :
    (ClosedBelow (lowSet m z) ∧ capped (lowSet m z) ((m-z)/2)) ∧
    (ClosedBelow (dual (highSet m z)) ∧ capped (dual (highSet m z)) ((m-z)/2)) := by
  simp only [ClosedBelow,capped,lowSet,highSet,dual,mem_filter,mem_univ,true_and,
    card_compl,Fintype.card_fin]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro s hs t ht; have := card_le_card ht; omega
  · intro s hs; omega
  · intro s hs t ht; have := card_le_card ht; omega
  · intro s hs
    have h : s.card ≤ m := by simpa using card_le_univ s
    omega

def solveBudget (j m z n : ℕ) :=
  tailBudget j m (Nat.clog 2 (m+2)) n (Nat.clog 2 (j*(m+1))) ((m:ℝ)/2-((m-z)/2 : ℕ))

end
end QLDPCEncoding.FastLine

namespace QLDPCEncoding.FastLine
open DegreeCorrection TailProjection TailEvaluation AdditiveFFT

abbrev KernelPair (I G A : Type) :=
  (ℕ → TailImage (I × G)) × (TailImage A → TailImage (I × G))

def kernelLayers {I G A K : Type} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    [Group G] {m : ℕ} (k : ℕ) (hz : 2^(k+1) < m)
    (layout : A × K ≃ I × G) (jo : Fin (Fintype.card A) ≃ A)
    (e : Finset (Fin m) ≃ K) (go : VisitOrder G) (ts : List (TranslationTerm I I G))
    (x : A → A → Bits (Finset (Fin m))) : Option (KernelPair I G A) := do
  let z := 2^(k+1)
  let p := Nat.clog 2 (Fintype.card A*(m+1))
  have hp : channels A (Fin m) ≤ 2^p := by
    rw [channels,Fintype.card_fin]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  let h := tails m z hz.le
  let l ← tailLayers (lowSet m z) e (Equiv.refl _) jo x hp (.low h.1.1 h.1.2)
  let d ← tailLayers (highSet m z) e (Equiv.refl _) jo x hp (.high h.2.1 h.2.2)
  let a := sparseRows go ts
  let v := (WireOrder.masks (Equiv.refl (Fin m))).toVisitOrder
  let ko : VisitOrder K := ⟨v.items.map e,v.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,v.all _,e.apply_symm_apply y⟩⟩
  let o := ((WireOrder.numbered jo).pairs (WireOrder.labels ko)).toVisitOrder
  pure (fun j => physicalSeed layout o a l d j k,fun b => physicalStep layout o ko a l d b k)

noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable (E : Subgroup G)
local instance : Fintype (G ⧸ E) := Fintype.ofFinite _
local instance : DecidableEq (G ⧸ E) := Classical.decEq _
local instance : Fintype E := Fintype.ofFinite _
local notation "R" => I × (G ⧸ E)
local notation "V" => Line (I × (G ⧸ E)) E

abbrev commOfSquare {K : Type} [Group K] (two : ∀ g : K, g ^ 2 = 1) : CommGroup K := by
  have hinv (x : K) : x⁻¹ = x := by
    have hx := two x
    rw [pow_two,mul_eq_one_iff_eq_inv] at hx
    exact hx.symm
  exact { (inferInstance : Group K) with
    mul_comm := fun x y => by rw [← hinv (x*y),mul_inv_rev,hinv x,hinv y] }

abbrev commKernel (two : ∀ g : E, g ^ 2 = 1) : CommGroup E := commOfSquare two

set_option maxHeartbeats 2400000 in
/-- The two branches of Theorem 3 with all tail circuits constructed. -/
theorem layoutIssued {J K : Type} [Fintype J] [DecidableEq J]
    [Group K] [Fintype K] [DecidableEq K] (two : ∀ g : K, g ^ 2 = 1)
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (m k : ℕ)
    (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (layout : J × K ≃ I × G) (U : (Matrix J J (MonoidAlgebra Bit K))ˣ)
    (hlayout : ∀ x p, regularLine M.val x (layout p) = regularLine U.val (x ∘ layout) p)
    (hback : ∀ x p, regularLine (M⁻¹).val x (layout p) = regularLine (U⁻¹).val (x ∘ layout) p)
    (jo : Fin (Fintype.card J) ≃ J) (go : VisitOrder G)
    (ts : List (TranslationTerm I I G)) (ht : ts.Perm (translationTerms M.val))
    (gen : Fin m → K) (e : Finset (Fin m) ≃ K)
    (he : letI := commOfSquare two
          ∀ s, e s = ∏ i ∈ s, gen i) :
    let l := solveBudget (Fintype.card J) m (2^(k+1)) (lowSet m (2^(k+1))).card
    let h := solveBudget (Fintype.card J) m (2^(k+1)) (highSet m (2^(k+1))).card
    let n := Fintype.card (J × K)
    let z := 2^(k+1)
    let u := sparseCost M.val
    let A := reduce J K U.val
    let x := inputs e (U⁻¹).val (cardOrder (Equiv.refl (Fin m)))
    ∃ result, kernelLayers k hz layout jo e go ts x = some result ∧
    (∀ j : ℕ, A ^ (2 ^ j : ℕ) = 1 → Issued (result.1 j) (regularLine (M⁻¹).val)
      (correctionCost n u l (u.power n (2^j*z)) h)) ∧
    (∀ (B : Matrix J J Bit) (b : Cost) (r : TailImage J), A * B = 1 → Issued r B.mulVecLin b →
      let v : Cost := ⟨Fintype.card K*b.gates,b.depth,Fintype.card K*b.work⟩
      Issued (result.2 r) (regularLine (M⁻¹).val)
        (correctionCost n u l (((v.thenDo u n).power n z).thenDo v n) h)) := by
  letI := commOfSquare two
  let z := 2^(k+1)
  let a := (m-z+1)/2
  let p := Nat.clog 2 (Fintype.card J*(m+1))
  have hp : channels J (Fin m) ≤ 2^p := by
    rw [channels,Fintype.card_fin]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have hm : 1 ≤ m := (Nat.zero_le _).trans_lt hz
  have hg : 128*Real.sqrt m*Nat.clog 2 (m+2) ≤ (m:ℝ)/2-((m-z)/2 : ℕ) := by
    have h : (2:ℝ)*((m-z)/2 : ℕ) + z ≤ m := by exact_mod_cast (show 2*((m-z)/2)+z ≤ m by omega)
    have heq : (z:ℝ) = (2:ℝ)^(k+1) := by simp [z]
    linarith
  obtain ⟨hl,hh⟩ := tails m z hz.le
  have cl := tailSolve (lowSet m z) gen e he (fun i => two _) (Equiv.refl _) jo U (Fintype.card_fin m) hm
    rfl rfl hg hp (.low hl.1 hl.2)
  have ch := tailSolve (highSet m z) gen e he (fun i => two _) (Equiv.refl _) jo U (Fintype.card_fin m) hm
    rfl rfl hg hp (.high hh.1 hh.2)
  obtain ⟨S,P,gl,dl,wl,el⟩ := cl
  obtain ⟨T,Q,gh,dh,wh,eh⟩ := ch
  let v := (AdditiveFFT.WireOrder.masks (Equiv.refl (Fin m))).toVisitOrder
  let ko : VisitOrder K := ⟨v.items.map e,v.unique.map e.injective,
    fun y => List.mem_map.mpr ⟨e.symm y,v.all _,e.apply_symm_apply y⟩⟩
  let o := ((AdditiveFFT.WireOrder.numbered jo).pairs
    (AdditiveFFT.WireOrder.labels ko)).toVisitOrder
  let c : TailImage (J × K) := ⟨S,P.layers⟩
  let d : TailImage (J × K) := ⟨T,Q.layers⟩
  let f := sparseRows go ts
  let result : KernelPair I G J :=
    (fun j => physicalSeed layout o f c d j k,fun b => physicalStep layout o ko f c d b k)
  refine ⟨result,?_,?_⟩
  · unfold kernelLayers
    dsimp only
    dsimp only [z] at el eh
    rw [el,eh]
    rfl
  · exact physicalBranches M a k layout U hlayout hback o ko f (sparseRows_spec go M.val ts ht)
      (project gen e J (lowSet m z)) (project gen e J (highSet m z))
      (low gen e he (fun i => two _) a) (high gen e he (fun i => two _) _)
      (c := c) (d := d) (l := solveBudget (Fintype.card J) m z (lowSet m z).card)
      (h := solveBudget (Fintype.card J) m z (highSet m z).card)
      ⟨P,rfl,gl,dl,wl⟩ ⟨Q,rfl,gh,dh,wh⟩

set_option maxHeartbeats 360000 in
/-- Specialization to the quotient representatives used for the existence theorem. -/
theorem kernelIssued (two : ∀ g : E, g ^ 2 = 1)
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (m k : ℕ)
    (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1))
    (layout : R × E ≃ I × G) (hlayout : layout = regroup E)
    (jo : Fin (Fintype.card R) ≃ R) (go : VisitOrder G)
    (ts : List (TranslationTerm I I G)) (ht : ts.Perm (translationTerms M.val))
    (gen : Fin m → E) (e : Finset (Fin m) ≃ E)
    (he : letI := commKernel E two
          ∀ s, e s = ∏ i ∈ s, gen i) :
    let l := solveBudget (Fintype.card R) m (2^(k+1)) (lowSet m (2^(k+1))).card
    let h := solveBudget (Fintype.card R) m (2^(k+1)) (highSet m (2^(k+1))).card
    let n := Fintype.card (R × E)
    let z := 2^(k+1)
    let u := sparseCost M.val
    let U := Units.map (expandedRegular E).toMonoidHom M
    let A := reduce R E U.val
    let x := inputs e (U⁻¹).val (cardOrder (Equiv.refl (Fin m)))
    ∃ result, kernelLayers k hz layout jo e go ts x = some result ∧
    (∀ j : ℕ, A ^ (2 ^ j : ℕ) = 1 → Issued (result.1 j) (regularLine (M⁻¹).val)
      (correctionCost n u l (u.power n (2^j*z)) h)) ∧
    (∀ (B : Matrix R R Bit) (b : Cost) (r : TailImage R), A * B = 1 → Issued r B.mulVecLin b →
      let v : Cost := ⟨Fintype.card E*b.gates,b.depth,Fintype.card E*b.work⟩
      Issued (result.2 r) (regularLine (M⁻¹).val)
        (correctionCost n u l (((v.thenDo u n).power n z).thenDo v n) h)) := by
  subst layout
  let U := Units.map (expandedRegular E).toMonoidHom M
  let f := regroup E (I := I)
  have hf : ∀ x p, regularLine M.val x (f p) = regularLine U.val (x ∘ f) p :=
    regroup_apply E M.val
  have hi : ∀ x p, regularLine (M⁻¹).val x (f p) = regularLine (U⁻¹).val (x ∘ f) p :=
    regroup_apply E (M⁻¹).val
  have h := layoutIssued (J := R) (K := E) two M m k hz hgap f U hf hi jo go ts ht gen e he
  exact h

set_option maxHeartbeats 1100000 in
/-- The two branches of Theorem 3 with all tail circuits constructed. -/
theorem kernel (two : ∀ g : E, g ^ 2 = 1)
    (M : (Matrix I I (MonoidAlgebra Bit G))ˣ) (m k : ℕ)
    (hcard : Fintype.card E = 2^m) (hz : 2^(k+1) < m)
    (hgap : 256*Real.sqrt m*Nat.clog 2 (m+2) ≤ (2:ℝ)^(k+1)) :
    let l := solveBudget (Fintype.card R) m (2^(k+1)) (lowSet m (2^(k+1))).card
    let h := solveBudget (Fintype.card R) m (2^(k+1)) (highSet m (2^(k+1))).card
    let n := Fintype.card (R × E)
    let z := 2^(k+1)
    let u := sparseCost M.val
    let A := reduce R E (expandedRegular E M.val)
    (∀ j : ℕ, A ^ (2 ^ j : ℕ) = 1 → Implements (regularLine (M⁻¹).val)
      (correctionCost n u l (u.power n (2^j*z)) h)) ∧
    (∀ (B : Matrix R R Bit) (b : Cost), A * B = 1 → Implements B.mulVecLin b →
      let v : Cost := ⟨Fintype.card E*b.gates,b.depth,Fintype.card E*b.work⟩
      Implements (regularLine (M⁻¹).val)
        (correctionCost n u l (((v.thenDo u n).power n z).thenDo v n) h)) := by
  letI := commKernel E two
  obtain ⟨d,gen,e,he⟩ := basis two
  have hd : d = m := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_finset,Fintype.card_fin,hcard] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc
  subst d
  let jo := (Fintype.equivFin R).symm
  let go := (WireOrder.numbered (Fintype.equivFin G).symm).toVisitOrder
  obtain ⟨r,_,first,next⟩ := kernelIssued E two M m k hz hgap (regroup E) rfl jo go
    (translationTerms M.val) (.refl _) gen e he
  constructor
  · intro j hj
    exact (first j hj).implements
  · intro B b hb cb
    obtain ⟨W,f,d,A,hg,hd,hw⟩ := cb
    let p : TailImage R := ⟨Bank.ordered (WireOrder.numbered (Fintype.equivFin W).symm),A.layers⟩
    exact (next B b p hb ⟨A,rfl,hg,hd,hw⟩).implements

end
end QLDPCEncoding.FastLine
