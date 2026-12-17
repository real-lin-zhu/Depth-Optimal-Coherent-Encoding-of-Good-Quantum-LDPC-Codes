import QLDPCEncoding.CompileForest
import QLDPCEncoding.InitialSlices

namespace QLDPCEncoding.AdditiveFFT.EvalTree
noncomputable section
open Finset
variable {m L B q : ℕ} {D : ℝ}

theorem positiveB (s : Settings m L B q D) : 1 ≤ B := by
  by_contra! h
  have := s.hb
  rw [show B = 0 by omega] at this
  norm_num at this

theorem simpleCost (s : Settings m L B q D)
    (hs : B*L^3 ≤ m) (ht : B^2*L^2 ≤ m) :
    gateLimit m L B L q ≤ 180*B*L^2*q ∧
    depthLimit m L B q L q ≤ q*(500*m) := by
  have hl := s.hl
  have hm := s.hm
  have hb := positiveB s
  have h1 : 1 ≤ B*L^2 := by change 0 < B*L^2; positivity
  have h2 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hu : unitCost L B ≤ 82*B*L^2 := by
    unfold unitCost combineSize
    nlinarith [Nat.mul_le_mul_left B h2]
  have hd : downDepth L B ≤ 144*B*L^2 := by
    unfold downDepth
    nlinarith [Nat.mul_le_mul_left B h2]
  have ha : batchDepth L B ≤ 59*B*L^2 := by
    unfold batchDepth combineDepth
    nlinarith [Nat.mul_le_mul_left B h2]
  constructor
  · have hx : (2*m+1)*q/2^L ≤ 3*q := by
      apply (Nat.div_le_iff_le_mul_add_pred (by positivity)).mpr
      have he := Nat.mul_le_mul_right q s.hpow
      have hh := Nat.mul_le_mul_right q hm
      nlinarith
    unfold gateLimit
    have he := Nat.mul_le_mul_right q hu
    nlinarith [Nat.mul_le_mul_right q h1]
  · have hx : 2*m+1+L*(downDepth L B+batchDepth L B)+4*B*batchDepth L B ≤ 500*m := by
      nlinarith [Nat.mul_le_mul_left L hd,Nat.mul_le_mul_left L ha,Nat.mul_le_mul_left B ha]
    unfold depthLimit
    convert Nat.mul_le_mul_left q hx using 1
    ring

abbrev FamilyLayers {K : Type} (t : K → Task) :=
  Σ w : Bank, List (List (CNOT (AdditionWires (FamilyIn t) (FamilyOut t) w.index.carrier)))

def familyLayers {K : Type} [Fintype K] [DecidableEq K] (o : VisitOrder K) (t : K → Task)
    (m L B k q : ℕ) : Option (FamilyLayers t) :=
  (compileForest m L B k q L t o).map fun c =>
    let pool : Bank := ⟨⟨Fin (3*q)⟩,WireOrder.numbered (Equiv.refl _)⟩
    ⟨c.memory.append pool,(Shared.readout c.layers c.output).publish (outputOrder o t)⟩

theorem familyCircuit {K : Type} [Fintype K] [DecidableEq K] (o : VisitOrder K) (t : K → Task)
    (s : Settings m L B q D) (hs : B*L^3 ≤ m) (ht : B^2*L^2 ≤ m)
    (h : ∀ i, Ready m L B q L D (t i)) (hv : volume t = q) {k : ℕ} (hk : D = (m:ℝ)/2-k) :
    ∃ (V : Bank) (A : CleanAddition (familyValue t) V.index.carrier),
      Fintype.card V.index.carrier ≤ 12*q ∧
      A.layers.flatten.length ≤ 400*B*L^2*q + q ∧
      A.layers.length ≤ 1000*m+1 ∧
      familyLayers o t m L B k q = some ⟨V,A.layers⟩ ∧
      A.layers.length = 2*(planIntervals m L B k q L (o.items.map (codeOf t))).depth m L B+1 ∧
      LayerBlock (emitTerminal m
        (planIntervals m L B k q L (o.items.map (codeOf t))).terminal).value
        (L * (B*(12*(10*L+1)+12))) A.layers := by
  obtain ⟨W,P,issued,w,g,d,dp,block⟩ := compileForest_spec s hk L t o h
  obtain ⟨A,ga,da,keep,hl⟩ := P.publish_blocks (outputOrder o t)
  rw [hv] at w g d
  have hq := s.hq
  obtain ⟨hg,hd⟩ := simpleCost s hs ht
  have h₁ := g.trans hg
  have h₂ := Nat.le_of_mul_le_mul_left (d.trans hd) hq
  have hc : Fintype.card (FamilyOut t) = q := by
    rw [← hv]
    simp only [Fintype.card_sigma,Task.outputSize,volume]
  rw [hc] at ga
  let pool : Bank := ⟨⟨Fin (3*q)⟩,WireOrder.numbered (Equiv.refl _)⟩
  refine ⟨W.append pool,A,?_,?_,?_,?_,da.trans (by rw [dp]),?_⟩
  · change Fintype.card (W.index.carrier ⊕ Fin (3*q)) ≤ _
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  · refine ga.le.trans ?_
    nlinarith only [h₁,Nat.zero_le (B*L^2*q)]
  · refine da.le.trans ?_
    omega
  · rw [familyLayers,issued,hl]
    rfl
  · have hh := keep block
    rw [zero_add] at hh
    exact hh

theorem sliceReady {k : ℕ} (s : Settings m L B q D) (hs : B*L^3 ≤ m)
    (hk : D = (m:ℝ)/2-k) (hb : D/(16*m)*B ≤ 2) (a : Task)
    (ha : a.dim + 3*L = m) (hc : a.cap = k) (hv : 2^(3*L)*a.volume = q) :
    Ready m L B q L D a := by
  have hm := s.hm
  have hl := s.hl
  have hmax : D ≤ (m:ℝ)/2 := by rw [hk]; simp
  have hlim : L*B ≤ splitLimit m L D := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    apply le_trans _ (Nat.le_ceil _)
    apply (le_div_iff₀ s.pos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)]
  have path : ((3*L+L*B*(10*L+1) : ℕ):ℝ) ≤ D := by
    apply le_trans (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlim) _))
    push_cast
    exact (TailEvaluation.pathBudget m D L (by exact_mod_cast hm)
      (by exact_mod_cast (show 1 ≤ L by omega)) s.hD hmax).1
  have he : 3*L+L*B*(10*L+1)+2 ≤ m := by
    have : ((3*L+L*B*(10*L+1)+2 : ℕ):ℝ) ≤ m := by
      rw [Nat.cast_add,Nat.cast_ofNat]; linarith [s.hd]
    exact_mod_cast this
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [hc]
    rw [Nat.cast_sub (by omega)]
    have he' : ((a.dim + 3*L : ℕ):ℝ) = m := by rw [ha]
    push_cast at he' path ⊢
    linarith
  · have hm' : 2*B ≤ 2^(3*L) := by
      have h₁ : B ≤ m := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^3)).trans hs
      exact (Nat.mul_le_mul_left 2 (h₁.trans s.hpow)).trans
        (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hb' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm' : ((2*B:ℕ):ℝ) ≤ _)
      s.pos.le
    rw [Nat.cast_mul,Nat.cast_ofNat] at hb'
    have hc : 2 ≤ D/(16*m)*(↑(2^(3*L):ℕ):ℝ) := by linarith [s.hb]
    rw [← hv,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

section
variable {P U : Type} [DecidableEq P] [DecidableEq U] [Fintype P] [Fintype U]

def sliceBank (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (k : ℕ) (W : Bank) : Bank :=
  let fibers := WireOrder.masks po
  let inputs := WireOrder.active vo k
  ⟨⟨SliceWork P U k W.index.carrier⟩,
    (WireOrder.family fibers fun _ => inputs).append
      ((WireOrder.family inputs fun _ => WireOrder.empty).append W.order)⟩

abbrev AdderImage (X Y : Type) :=
  Σ w : Bank, List (List (CNOT (AdditionWires X Y w.index.carrier)))

def slicedLayers (po : Fin (Fintype.card P) ≃ P) (vo : Fin (Fintype.card U) ≃ U)
    (m L B k q : ℕ) : Option (AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U))) :=
  let t := fun _ : Finset P => (⟨⟨U⟩,k,vo⟩ : Task)
  (familyLayers (WireOrder.masks po).toVisitOrder t m L B k q).map fun c =>
    ⟨sliceBank po vo k c.1,joinSliceLayers k po vo c.2⟩

end

theorem slicedAdder {P U : Type} [DecidableEq P] [DecidableEq U] [Fintype P] [Fintype U]
    (prefixOrder : Fin (Fintype.card P) ≃ P) (order : Fin (Fintype.card U) ≃ U) (k : ℕ) (s : Settings m L B q D) (hs : B*L^3 ≤ m) (ht : B^2*L^2 ≤ m)
    (hp : Fintype.card P = 3*L) (hu : Fintype.card U + 3*L = m) (hq : q = 2^m)
    (hk : D = (m:ℝ)/2-k) (hb : D/(16*m)*B ≤ 2) :
    ∃ (V : Bank) (A : CleanAddition (eval (P ⊕ U) k) V.index.carrier),
      Fintype.card V.index.carrier ≤ 13*q ∧
      A.layers.flatten.length ≤ 420*B*L^2*q ∧ A.layers.length ≤ 1020*m ∧
      slicedLayers prefixOrder order m L B k q = some ⟨V,A.layers⟩ ∧
      A.layers.length = slicedDepth m L B k ∧
      LayerBlock (emitTerminal m (numericPlan m L B k).terminal).value
        (2*(3*L)+1+L*(B*(12*(10*L+1)+12))) A.layers := by
  let a : Task := ⟨⟨U⟩,k,order⟩
  have ha : a.dim + 3*L = m := hu
  let t := fun _ : Finset P => a
  have hv : 2^(3*L)*a.volume = q := by
    rw [Task.volume,← pow_add,add_comm,ha,hq]
  have hvol : volume t = q := by
    simp only [volume,t,sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,hp]
    exact hv
  have hm := s.hm
  have hl := s.hl
  have hr := sliceReady s hs hk hb a ha rfl hv
  let visits : VisitOrder (Finset P) :=
    ⟨subsets prefixOrder,(subsets_spec prefixOrder).1,(subsets_spec prefixOrder).2.1⟩
  obtain ⟨W,C,w,g,d,issued,dp⟩ := familyCircuit visits t s hs ht (fun _ => hr) hvol hk
  obtain ⟨A,da,ga,keep,ha'⟩ := joinSlices k prefixOrder order C
  refine ⟨sliceBank prefixOrder order k W,A,?_,?_,?_,?_,?_⟩
  · change Fintype.card (SliceWork P U k W.index.carrier) ≤ _
    rw [sliceStorage,hp]
    have hw : 2^(3*L)*Fintype.card (Active U k) ≤ q :=
      (Nat.mul_le_mul_left _ a.inputSize).trans_eq hv
    omega
  · apply ga.trans
    rw [hp,mul_assoc (2*(3*L)+1)]
    have hw : 2^(3*L)*Fintype.card (Active U k) ≤ q :=
      (Nat.mul_le_mul_left _ a.inputSize).trans_eq hv
    have h₁ : 2*(2*(3*L)+1)+1 ≤ 20*B*L^2 := by
      nlinarith [Nat.mul_le_mul_right (L^2) (positiveB s)]
    nlinarith [Nat.mul_le_mul_left (2*(3*L)+1) hw,Nat.mul_le_mul_right q h₁]
  · refine da.le.trans ?_
    rw [hp]
    omega
  · change (familyLayers visits t m L B k q).map
        (fun c => (⟨sliceBank prefixOrder order k c.1,joinSliceLayers k prefixOrder order c.2⟩ :
          AdderImage (Active (P ⊕ U) k) (Finset (P ⊕ U)))) = _
    rw [issued,ha']
    rfl
  · have hx : visits.items.map (codeOf t) =
        List.replicate (2^(3*L)) (TaskCode.mk (m-3*L) k false) := by
      change (subsets prefixOrder).map (fun _ => taskCode a false) = _
      rw [List.map_const',(subsets_spec prefixOrder).2.2,hp]
      unfold taskCode
      rw [show a.dim = m-3*L by omega]
    have block := keep dp.2
    rw [hp,hx,hq] at block
    refine ⟨?_,block⟩
    refine da.trans ?_
    rw [hp,dp.1,hx,hq]
    rfl

end
end QLDPCEncoding.AdditiveFFT.EvalTree
