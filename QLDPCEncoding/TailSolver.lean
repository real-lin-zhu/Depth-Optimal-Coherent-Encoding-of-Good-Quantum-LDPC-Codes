import QLDPCEncoding.TailOrder

namespace QLDPCEncoding.TailProjection
noncomputable section
open Finset TailEvaluation FastLine AdditiveFFT DegreeCorrection

def evalCharge (m L n : ℕ) (D : ℝ) :=
  ⌈2^66 * evaluationScale m L D⌉₊ + (4*(n+2*(m*n))+4*n)

def tailBudget (j m L n p : ℕ) (D : ℝ) : Cost :=
  let a := evalCharge m L n D
  let c := j*(m+1)
  let b := 4*(rankGates m j c p*n) + 4*(j*n)
  ⟨2*(j*(4*a+2*2^m+2*n)) + (2*b+j*a),
   2*(4*(1022*m)+4)+(2*(4*(8*m+24*p+31)+4)+1022*m),
   j*n+(j*(2^m+(n+14*2^m))+(j*n+((2*(j*n)+rankSpace c p*n)+j*(14*2^m))))⟩

variable {I G J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Finset (Finset I)) {m L p k : ℕ} {D : ℝ}

def capped (k : ℕ) := ∀ a ∈ E, a.card ≤ k

inductive TailPlan (k : ℕ) where
  | low (closed : ClosedBelow E) (cap : capped E k)
  | high (closed : ClosedBelow (dual E)) (cap : capped (dual E) k)

variable {E} in
def TailPlan.other (p : TailPlan E k) : TailPlan (dual E) k :=
  match p with
  | .low h c => .high (by rw [dualDual]; exact h) (by rw [dualDual]; exact c)
  | .high h c => .low h c

def upperBank (order : Fin m ≃ I) : Bank :=
  let b := WireOrder.raw (dualOrder E (supportOrder order E)) inferInstance
    ((WireTag.masks order).restrict (fun s => s ∈ dual E))
  ⟨⟨BorrowedReadout.Bank (dual E) (dual E) Empty⟩,
    b.append (b.append WireOrder.empty)⟩

def coordinateLayers (order : Fin m ≃ I) (p : TailPlan E k) :
    Option (EvalTree.AdderImage E (Finset I)) :=
  match p with
  | .low _ hc => forwardLayers order E hc
  | .high hd _ => some ⟨upperBank E order,upperLayers E
      (WireOrder.numbered order).toVisitOrder (supportOrder order E) hd⟩

theorem coordinate (order : Fin m ≃ I) (hi : Fintype.card I = m) (hm : 1 ≤ m)
    (hl : L = Nat.clog 2 (m+2)) (hk : D = (m:ℝ)/2-k) (hd : 128*Real.sqrt m*L ≤ D)
    (plan : TailPlan E k) :
    ∃ (V : Bank) (A : CleanAddition (evaluation E) V.index.carrier),
      Fintype.card V.index.carrier ≤ 14*2^m ∧
      A.layers.flatten.length ≤ evalCharge m L E.card D ∧ A.layers.length ≤ 1022*m ∧
      coordinateLayers E order plan = some ⟨V,A.layers⟩ := by
  cases plan with
  | low _ hc =>
    obtain ⟨V,A,w,g,d,_,⟨o,ha⟩,_⟩ := evaluationForward order E hc hi hm hl hk hd
    refine ⟨⟨V,o⟩,A,w,?_,d,ha⟩
    unfold evalCharge
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.cast_le (α := ℝ) |>.mp (g.trans (Nat.le_ceil _))
  | high hc _ =>
    obtain ⟨A,d,g,w,ha⟩ := upperCircuit E (WireOrder.numbered order).toVisitOrder
      (supportOrder order E) hc
    rw [hi] at d g
    have h : E.card ≤ 2^m := by simpa [hi] using card_le_univ E
    refine ⟨upperBank E order,A,w.le.trans (by omega),?_,d.le.trans (by omega),?_⟩
    · exact g.trans (Nat.le_add_left _ _)
    · rw [ha]; rfl

variable [CommGroup G] [Fintype G] [DecidableEq G]
  (gen : I → G) (e : Finset I ≃ G)
  (he : ∀ s, e s = ∏ i ∈ s, gen i) (hg : ∀ i, gen i ^ 2 = 1)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

abbrev TailImage (X : Type) :=
  Σ w : Bank, List (List (CNOT (AdditionWires X X w.carrier)))

def middleLayers (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I)) (hp : channels J I ≤ 2^p) (plan : TailPlan E k) :
    TailImage (J × E) :=
  let o := supportOrder order E
  match plan with
  | .low hc _ => ⟨Bank.ordered (rankOrder E (supportOrder order E) jo p),productRows E hc (cardOrder order) o jo x hp⟩
  | .high hc _ => ⟨Bank.ordered (highOrder E (supportOrder order E) jo p),highRows E (cardOrder order) o jo x hp hc⟩

include he hg in
omit [DecidableEq G] in
theorem middle (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (M : Matrix J J (MonoidAlgebra Bit G))
    (hp : channels J I ≤ 2^p) (plan : TailPlan E k) :
    ∃ (W : Bank) (A : CleanAddition (inner gen e E M) W.carrier),
      A.layers.length ≤ 4*(8*Fintype.card I+24*p+31)+4 ∧
      A.layers.flatten.length ≤ 4*(rankGates (Fintype.card I) (Fintype.card J)
        (channels J I) p * E.card) + 4*(Fintype.card J*E.card) ∧
      Fintype.card W.carrier ≤ 2*(Fintype.card J*E.card) + rankSpace (channels J I) p * E.card ∧
      middleLayers E order jo (inputs e M (cardOrder order)) hp plan = ⟨W,A.layers⟩ := by
  cases plan with
  | low hc _ =>
    obtain ⟨A,d,g,w,ha⟩ := lowProduct E hc gen e he hg M (cardOrder order)
      (supportOrder order E) jo p hp
    refine ⟨Bank.ordered (rankOrder E (supportOrder order E) jo p),A,d.le.trans (by omega),
      g.trans (by omega),w.le.trans (by omega),?_⟩
    rw [ha]; rfl
  | high hc _ =>
    obtain ⟨A,d,g,w,ha⟩ := highProduct E gen e he hg M (cardOrder order)
      (supportOrder order E) jo hc p hp
    refine ⟨Bank.ordered (highOrder E (supportOrder order E) jo p),A,d.le,g,w.le,?_⟩
    rw [ha]; rfl

def tailLayers (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (x : J → J → Bits (Finset I)) (hp : channels J I ≤ 2^p) (plan : TailPlan E k) :
    Option (TailImage (J × G)) := do
  let a ← coordinateLayers E order plan
  let c ← coordinateLayers (dual E) order plan.other
  let b := middleLayers E order jo x hp plan
  let j := (WireOrder.numbered jo).toVisitOrder
  let X := extractRows e E j (supportOrder order E) (WireOrder.masks order).toVisitOrder a.2
  let Z := expandRows e E j c.2
  pure ⟨tailBank E (supportOrder order E) jo order a.1 b.1 c.1,
    CleanAddition.composeLayers X (CleanAddition.composeLayers b.2 Z)⟩

include he hg in
theorem tailSolve (order : Fin m ≃ I) (jo : Fin (Fintype.card J) ≃ J)
    (U : (Matrix J J (MonoidAlgebra Bit G))ˣ)
    (hi : Fintype.card I = m) (hm : 1 ≤ m)
    (hl : L = Nat.clog 2 (m+2)) (hk : D = (m:ℝ)/2-k) (hd : 128*Real.sqrt m*L ≤ D)
    (hp : channels J I ≤ 2^p)
    (plan : TailPlan E k) :
    let b := tailBudget (Fintype.card J) m L E.card p D
    ∃ (S : Bank) (P : CleanAddition (restricted U (project gen e J E)) S.carrier),
      P.layers.flatten.length ≤ b.gates ∧ P.layers.length ≤ b.depth ∧
      Fintype.card S.carrier ≤ b.work ∧
      tailLayers E e order jo (inputs e (U⁻¹).val (cardOrder order)) hp plan =
        some ⟨S,P.layers⟩ := by
  obtain ⟨V,A,w,g,d,ha⟩ := coordinate E order hi hm hl hk hd plan
  obtain ⟨W,C,wc,gc,dc,hc⟩ := coordinate (dual E) order hi hm hl hk hd plan.other
  obtain ⟨B,Y,dy,gy,wy,hy⟩ := middle E gen e he hg order jo (U⁻¹).val hp plan
  let j := (WireOrder.numbered jo).toVisitOrder
  obtain ⟨X,gx,dx,hx⟩ := extractCircuit e E J j (supportOrder order E)
    (WireOrder.masks order).toVisitOrder A
  obtain ⟨Z,gz,dz,hz⟩ := expandCircuit gen e he E J j C
  obtain ⟨P,gp,dp,wp,hs⟩ := compile gen e E U X Y Z
  have hcard : (dual E).card = E.card := by simpa using Fintype.card_congr (flip E)
  rw [hcard] at gc
  simp only [channels,hi] at dy gy wy
  simp only [gx,gz,Fintype.card_finset,Fintype.card_coe,hi] at gp
  simp only [dx,dz] at dp
  refine ⟨tailBank E (supportOrder order E) jo order V B W,P,gp.trans ?_,dp.trans ?_,wp.trans ?_,?_⟩
  · simp only [tailBudget]; gcongr
  · simp only [tailBudget]; omega
  · simp only [tailBudget,BorrowedReadout.Bank,AdditionWires,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_finset,Fintype.card_coe,hi]; gcongr
  · rw [hs,hx,hz]
    unfold tailLayers
    rw [ha,hc,hy]
    rfl

end
end QLDPCEncoding.TailProjection
