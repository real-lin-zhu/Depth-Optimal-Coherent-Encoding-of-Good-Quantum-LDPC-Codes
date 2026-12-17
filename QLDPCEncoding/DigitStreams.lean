import QLDPCEncoding.ScannedRows
import QLDPCEncoding.JointStreams

namespace QLDPCEncoding.AddressLevel
open OrderedNativeChecks GroupDigits GroupEnumeration
variable {A : Type} {a r f b : ℕ} (R : Recipe A) (labels : Fin a ≃ A)
  (flip : A → A) (H J : Matrix (Fin r) A Bit) (u : Fin b → Bits A) (v : Fin f → Bits A)

def Recipe.digitStreams (t : ℕ) : Option (Counted (List Bool × List Bool)) :=
  (R.digitProgram t).map fun ⟨Z,G⟩ =>
    let xs := G.scan
    let x := issue Z G labels flip (fun h => (h,h)) H v xs.value
    let z := issue Z G labels flip (fun h => (!h,h)) u J xs.value
    ⟨(x.value,z.value),Z.setup+xs.work+x.work+z.work⟩

theorem Recipe.digitStreams_spec {t : ℕ} {B : AddressLevel A} {out}
    (ha : 0 < a) (hb : R.run t = some B) (ho : R.joint labels flip H J u v t = some out) :
    ∃ z, R.digitStreams labels flip H J u v t = some z ∧ z.value = out.value ∧
      let N := a*(a*B.n)
      z.work ≤ expansion R.height (Nat.clog 2 N) * out.work +
        setupFactor R.height r f b*N*(1+Nat.log 2 N)^2 := by
  rw [run,← digitProgram_build] at hb
  rw [joint,← digitProgram_build] at ho
  rw [digitStreams]
  cases hd : R.digitProgram t with
  | none => simp [hd] at hb
  | some z =>
    obtain ⟨Z,G⟩ := z
    rw [hd,Option.map_some,Option.map_some] at hb ho
    cases hb
    cases ho
    rw [Option.map_some]
    obtain ⟨hx,bx⟩ := stream_spec labels Z G.toGroupDigits flip
      (checkOrder (Equiv.refl _) (Equiv.refl _) Z.level.order) (fun h => (h,h)) H v
    obtain ⟨hz,bz⟩ := stream_spec labels Z G.toGroupDigits flip
      (checkOrder (Equiv.refl _) (Equiv.refl _) Z.level.order) (fun h => (!h,h)) u J
    obtain ⟨ex,cx⟩ := issue_eq Z G labels flip (fun h => (h,h)) H v
    obtain ⟨ez,cz⟩ := issue_eq Z G labels flip (fun h => (!h,h)) u J
    refine ⟨_,rfl,Prod.ext (ex.trans hx) (ez.trans hz),?_⟩
    dsimp only
    have hs := setup_le Z G ((Nat.le_mul_of_pos_left Z.level.n ha).trans
      (Nat.le_mul_of_pos_left _ ha)) r f b
    have ht := Nat.le_mul_of_pos_left Z.setup
      (show 0 < expansion R.height (Nat.clog 2 (a*(a*Z.level.n))) by unfold expansion; omega)
    rw [cx,cz,Nat.mul_add,Nat.mul_add]
    omega

theorem expansion_le (h N : ℕ) :
    expansion h (Nat.clog 2 N) ≤ (32*h+66)*(1+Nat.log 2 N) := by
  have hl : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) N).le
  unfold expansion
  nlinarith [Nat.mul_le_mul_left (16*h+25) hl]

theorem digitStreams_budget {N h C d w : ℕ} (hw : w ≤ C*N*(1+Nat.log 2 N)^d)
    (r f b : ℕ) :
    expansion h (Nat.clog 2 N)*w + setupFactor h r f b*N*(1+Nat.log 2 N)^2 ≤
      ((32*h+66)*C+setupFactor h r f b)*N*(1+Nat.log 2 N)^(d+2) := by
  have h1 : 0 < 1+Nat.log 2 N := by omega
  have p := Nat.pow_le_pow_right h1 (by omega : d+1 ≤ d+2)
  have q := Nat.pow_le_pow_right h1 (by omega : 2 ≤ d+2)
  refine (Nat.add_le_add_right (Nat.mul_le_mul (expansion_le _ _) hw) _).trans ?_
  conv_rhs => rw [Nat.add_mul _ (setupFactor _ _ _ _),Nat.add_mul]
  apply Nat.add_le_add
  · refine le_trans ?_ (Nat.mul_le_mul_left _ p)
    rw [pow_succ (1+Nat.log 2 N) d]
    exact le_of_eq (by ring)
  · exact Nat.mul_le_mul_left _ q

theorem Recipe.digitStreams_limit (ha : 0 < a) (hh : 0 < R.height) :
    ∃ C d : ℕ, ∀ t B, R.Bounded t B → R.run t = some B →
      let n := a*(a*B.n)
      ∃ z, R.digitStreams labels flip H J u v t = some z ∧
        z.value = ((writeRows (xRecords B labels flip H v)).value,
          (writeRows (zRecords B labels flip J u)).value) ∧
        z.work ≤ C*n*(1+Nat.log 2 n)^d := by
  obtain ⟨C,d,h⟩ := R.joint_spec labels flip H J u v ha hh
  refine ⟨(32*R.height+66)*C+setupFactor R.height r f b,d+2,?_⟩
  intro t B hb hr n
  obtain ⟨out,ho,hv,hw⟩ := h t B hb
  obtain ⟨z,hz,he,hc⟩ := R.digitStreams_spec labels flip H J u v ha hr ho
  exact ⟨z,hz,he.trans hv,hc.trans (digitStreams_budget hw r f b)⟩

variable [Fintype A] [Nonempty A] {Y : ℕ → Type} [∀ t, Group (Y t)] [∀ t, Fintype (Y t)]
  (U : Module.Basis (Fin b) Bit H.mulVecLin.ker)
  (V : Module.Basis (Fin f) Bit J.mulVecLin.ker)
  (L : ∀ t, PairedLabels A (Y t)) {height : ℕ}

theorem Streamed.digitStreams (hs : Streamed H J U V L height) (hh : 0 < height) :
    ∃ (T : Recipe A) (as : Fin (Fintype.card A) ≃ A) (rev : A → A) (C d : ℕ),
      ∀ t, let _ : DecidableEq (Y t) := Classical.decEq _
           let N := Fintype.card (Face A A (Y t))
           let u := fun i => (U i).val
           let v := fun i => (V i).val
           ∃ B out, T.run t = some B ∧ CheckListing B as rev H J (L t) U V ∧
             T.digitStreams as rev H J u v t = some out ∧
             out.value = ((writeRows (xRecords B as rev H v)).value,
               (writeRows (zRecords B as rev J u)).value) ∧
             out.work ≤ C*N*(1+Nat.log 2 N)^d := by
  obtain ⟨T,as,rev,C,d,h⟩ := Streamed.joint H J U V L hs hh
  refine ⟨T,as,rev,(32*T.height+66)*C+setupFactor T.height r f b,d+2,fun t => ?_⟩
  let _ : DecidableEq (Y t) := Classical.decEq _
  obtain ⟨B,out,hB,hchecks,e,v,w⟩ := h t
  obtain ⟨z,hz,he,hc⟩ := T.digitStreams_spec as rev H J
    (fun i => (U i).val) (fun i => (V i).val) Fintype.card_pos hB e
  refine ⟨B,z,hB,hchecks,hz,he.trans v,?_⟩
  obtain ⟨wires,_⟩ := hchecks
  have hN := Fintype.card_congr wires
  rw [Fintype.card_fin] at hN
  rw [hN] at hc
  exact hc.trans (digitStreams_budget w r f b)

end QLDPCEncoding.AddressLevel
