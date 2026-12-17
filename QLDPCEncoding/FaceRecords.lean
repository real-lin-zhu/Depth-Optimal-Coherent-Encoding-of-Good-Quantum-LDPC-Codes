import QLDPCEncoding.BundleEncoder
import QLDPCEncoding.AddressChecks
import QLDPCEncoding.ScheduleListing

namespace QLDPCEncoding.AddressLevel
open OrderedTranslationTerms OrderedNativeChecks BitListing
variable {A : Type} [Fintype A] [DecidableEq A] {r a b f : ℕ}
    (B : AddressLevel A) (labels : Fin a ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)

def hadamards :=
  (enumerate (faceOrder labels B)).filter fun w => decide
    ((w.1 ∈ Finset.univ.map D.first ∧ w.2.1 ∉ Finset.univ.map E.first) ∨
     (w.1 ∈ Finset.univ.map D.second ∧ w.2.1 ∉ Finset.univ.map E.second))

theorem hadamards_spec [Group B.X] [Fintype B.X] [DecidableEq B.X]
    (L : PairedLabels A B.X) (hf : L.inverse = flip) (hp : IsPGroup 2 B.X) :
    let S := systematicXSites (D.atGroup L hf hp) (E.atGroup L.reverseTranslations hf hp)
    let hs := hadamards B labels D E
    hs.Nodup ∧ (∀ w, w ∈ hs ↔ w ∈ S) ∧ hs.length = Nat.card S := by
  intro S hs
  have hn : hs.Nodup := (enumerate_nodup _).filter _
  have he (w) : w ∈ hs ↔ w ∈ S := by
    simp only [hs,hadamards,List.mem_filter,mem_enumerate,true_and,decide_eq_true_eq]
    rfl
  refine ⟨hn,he,?_⟩
  have hs' : (hs.toFinset : Set (Face A A B.X)) = S := by
    ext w
    simp [he]
  rw [← hs']
  change hs.length = Nat.card ↥hs.toFinset
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup hn]

variable (u : Fin b → Bits A) (v : Fin f → Bits A)

def faceRecords (ls : List (List (CNOT (Face A A B.X)))) : Records (Face A A B.X) :=
  let x := emitX B.ops.mul B.label B.label flip flip labels labels
    (Equiv.refl _) (Equiv.refl _) B.order H v
  let z := emitZ B.ops.mul B.label B.label flip flip labels labels
    (Equiv.refl _) (Equiv.refl _) B.order u J
  ((x.map Prod.snd,z.map Prod.snd),hadamards B labels D E,ls)

theorem faceRecords_indices (ls : List (List (CNOT (Face A A B.X)))) :
    let y := faceRecords B labels D E u v ls
    let w := (faceOrder labels B).symm
    y.1.1.map (List.map w) = (xRecords B labels flip H v).map Prod.snd ∧
    y.1.2.map (List.map w) = (zRecords B labels flip J u).map Prod.snd := by
  simp only [faceRecords,xRecords,zRecords,indices,List.map_map,Function.comp_def,and_self]

theorem faceRecords_work (ls : List (List (CNOT (Face A A B.X)))) :
    let x := faceRecords B labels D E u v ls
    let n := a*(a*B.n)
    let rows := 2*(r*(f*B.n))+2*(b*(r*B.n))
    let gates := (hadamards B labels D E).length + ls.flatten.length
    (serialize (faceOrder labels B).symm x).work ≤
      128*((5 + 2*rows + 2*(1+ls.length)) + (rows*a^2 + 2*gates)*(1+Nat.clog 2 n)) := by
  intro x n rows gates
  have hx := incidenceCount B.ops.mul B.label B.label flip flip labels labels
    (checkOrder (Equiv.refl _) (Equiv.refl _) B.order) (fun h => (h,h)) H v
  have hz := incidenceCount B.ops.mul B.label B.label flip flip labels labels
    (checkOrder (Equiv.refl _) (Equiv.refl _) B.order) (fun h => (!h,h)) u J
  apply outputWorkRows rows _ x a gates (1+ls.length) _ _ _ le_rfl le_rfl
  · exact le_of_eq (congrArg₂ (· + ·) hx.1 hz.1)
  · rw [pow_two]; exact hx.2.trans_eq (congrArg (· * (a*a)) hx.1.symm)
  · rw [pow_two]; exact hz.2.trans_eq (congrArg (· * (a*a)) hz.1.symm)

end QLDPCEncoding.AddressLevel
