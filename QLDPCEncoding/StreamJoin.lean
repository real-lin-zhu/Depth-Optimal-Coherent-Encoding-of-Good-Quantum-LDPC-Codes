import QLDPCEncoding.KeyOutput
import QLDPCEncoding.DigitStreams

namespace QLDPCEncoding.BitListing
variable {W : Type} {n : ℕ}

def joinStreams (checks : Counted (List Bool × List Bool)) (sites : Counted (List Bool))
    (gates : Counted (List (List (Fin n × Fin n)))) : Counted (List Bool) :=
  let a := appendWithWork checks.value.1 checks.value.2
  let b := concatWithWork sites (layered writePair gates.value)
  let z := concatWithWork a b
  ⟨z.value,checks.work+gates.work+z.work⟩

theorem joinStreams_spec (addr : W ≃ Fin n) (x : Records W)
    (checks : Counted (List Bool × List Bool)) (sites : Counted (List Bool))
    (gates : Counted (List (List (Fin n × Fin n))))
    (hc : checks.value = ((layered (wire addr) x.1.1).value,(layered (wire addr) x.1.2).value))
    (hs : sites.value = (listWithWork (wire addr) x.2.1).value) :
    let out := joinStreams checks sites gates
    let old := pack addr x gates
    out.value = old.value ∧ out.work ≤ checks.work+sites.work+old.work := by
  constructor
  · simp only [joinStreams,pack,writePlaced,concatWithWork_value,appendWithWork_value,hc,hs]
  · simp only [joinStreams,pack,writePlaced,concatWithWork,hc,hs]
    omega

end QLDPCEncoding.BitListing

namespace QLDPCEncoding.AddressLevel
open BitListing OrderedTranslationTerms OrderedNativeChecks
variable {A : Type} [Fintype A] [DecidableEq A] {r b f a h : ℕ}
    (B : AddressLevel A) (labels : Fin a ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (u : Fin b → Bits A) (v : Fin f → Bits A)

theorem check_prefix :
    let x := faceRecords B labels D E u v []
    let addr := (faceOrder labels B).symm
    ((writeRows (xRecords B labels flip H v)).value,(writeRows (zRecords B labels flip J u)).value) =
      ((layered (wire addr) x.1.1).value,(layered (wire addr) x.1.2).value) := by
  simp only [faceRecords,xRecords,zRecords,writeRows,indices,layered,List.map_map,
    Function.comp_def,listWithWork_value,list,List.flatMap_map]
  rfl

def GroupEnumeration.siteOutput (G : GroupEnumeration B h) : Counted (List Bool) := do
  let xs ← G.scan
  let ws := enumerate labels ×ˢ (enumerate labels ×ˢ xs)
  let keep := ws.filter fun w => decide
    ((w.1 ∈ Finset.univ.map D.first ∧ w.2.1 ∉ Finset.univ.map E.first) ∨
     (w.1 ∈ Finset.univ.map D.second ∧ w.2.1 ∉ Finset.univ.map E.second))
  let t := listWithWork (G.writeFace labels) keep
  (⟨t.value,a*(a*B.n)*(8*r+12)+t.work⟩ : Counted _)

theorem GroupEnumeration.siteOutput_spec (G : GroupEnumeration B h) :
    let t := siteOutput B labels D E G
    let xs := hadamards B labels D E
    t.value = (listWithWork (wire (faceOrder labels B).symm) xs).value ∧
      t.work = G.scan.work+(a*(a*B.n)*(8*r+12)+(listWithWork (G.writeFace labels) xs).work) := by
  simp only [siteOutput,Counted.bind_value,Counted.bind_work,G.scan_eq,hadamards,faceOrder,
    enumerate_prod,listWithWork_value,(G.writeFace_spec labels _).1]
  exact ⟨trivial,trivial⟩

def siteConstant (h r : ℕ) := 16*(2*h+1)+(8*r+12+3*(32*h+66))

theorem GroupEnumeration.siteOutput_le (G : GroupEnumeration B h) (ha : 0 < a) :
    let n := a*(a*B.n)
    (siteOutput B labels D E G).work ≤ siteConstant h r*n*(1+Nat.log 2 n)^2 := by
  intro n
  let l := 1+Nat.log 2 n
  let w := Nat.clog 2 n
  have hq : B.n ≤ n := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ ha)
  have hn : 0 < n := (enough B).trans_le hq
  have hl : 1 ≤ l := Nat.le_add_right _ _
  have hw : w ≤ l := by
    rw [show l = Nat.log 2 n+1 from add_comm _ _]
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
  have hscan : G.scan.work ≤ 16*(2*h+1)*n*l^2 := by
    apply (G.scan_le w (hq.trans (Nat.le_pow_clog (by decide) _))).trans
    exact (Nat.mul_le_mul hq (Nat.mul_le_mul_left (2*h+1)
      (show (w+3)^2 ≤ 16*l^2 by nlinarith))).trans_eq (by ring)
  let xs := hadamards B labels D E
  let f := G.writeFace labels
  have hx : xs.length ≤ n := by
    apply (List.length_filter_le _ _).trans
    simp [enumerate,n]
  have hf (p : Face A A B.X) : (f p).value.length = w := by
    unfold f
    rw [(G.writeFace_spec labels p).1,wire_width]
  have he : (listWithWork f xs).value.length ≤ 3*n*l := by
    simp only [listWithWork_value,length_list,hf,List.map_const',List.sum_replicate_nat]
    have hs : n ≤ n*l := Nat.le_mul_of_pos_right _ hl
    nlinarith [Nat.mul_le_mul hx hw]
  have hc : (listWithWork f xs).work ≤ (32*h+66)*l*(3*n*l) := by
    refine (listWithWork_work_le f xs ((16*h+25)*(w+1)) ?_).trans (Nat.mul_le_mul ?_ he)
    · intro p _
      rw [hf,mul_assoc,← pow_two]
      exact (G.writeFace_spec labels p).2
    · exact (Nat.le_add_right _ 8).trans (expansion_le h n)
  rw [(siteOutput_spec B labels D E G).2]
  have hb : n*(8*r+12) ≤ n*(8*r+12)*l^2 := Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.add_le_add hscan (Nat.add_le_add hb hc)).trans_eq
    (by unfold siteConstant l; ring)

end QLDPCEncoding.AddressLevel
