import QLDPCEncoding.AdditiveFFT
import QLDPCEncoding.ButterflyCircuit
import QLDPCEncoding.EmbeddedLayers

namespace QLDPCEncoding.AdditiveFFT
noncomputable section
open ButterflyCircuit
variable {K I : Type} [Field K] [CharP K 2] [Algebra Bit K]
  [AddCommGroup I] [Fintype I] [DecidableEq I]
  (e : K ≃ₗ[Bit] Bits I)

def matrix (c : K) : Matrix I I Bit :=
  LinearMap.toMatrix' (e.toLinearMap.comp ((LinearMap.mul Bit K c).comp e.symm.toLinearMap))

omit [CharP K 2] [AddCommGroup I] in
theorem matrixRun (c y : K) : (matrix e c).mulVec (e y) = e (c*y) := by
  change (matrix e c).mulVecLin (e y) = _
  rw [matrix,← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  simp

abbrev ArrayWire (B : Type) (l : List K) (I : Type) := B × Path l × I

def encode {B : Type} (l : List K) (f : B → Path l → K) : Bits (ArrayWire B l I) :=
  fun p => e (f p.1 p.2.1) p.2.2

instance pathFinite (l : List K) : Finite (Path l) := by
  induction l with
  | nil => exact inferInstanceAs (Finite Unit)
  | cons b l ih =>
    let _ := ih
    exact inferInstanceAs (Finite (Bool × Path l))

noncomputable instance pathFintype (l : List K) : Fintype (Path l) := Fintype.ofFinite _
noncomputable instance pathDec (l : List K) : DecidableEq (Path l) := Classical.decEq _

variable {B : Type} [Fintype B] [DecidableEq B]

def top (b : K) (l : List K) : Wire (B × Path l) I ≃ ArrayWire B (b::l) I :=
  ⟨fun p => (p.1.1,(p.2.1,p.1.2),p.2.2),
    fun p => ((p.1,p.2.1.2),p.2.1.1,p.2.2),fun _ => rfl,fun _ => rfl⟩

def child (b : K) (l : List K) : ArrayWire (B × Bool) l I ≃ ArrayWire B (b::l) I :=
  ⟨fun p => (p.1.1,(p.1.2,p.2.1),p.2.2),
    fun p => ((p.1,p.2.1.1),p.2.1.2,p.2.2),fun _ => rfl,fun _ => rfl⟩

def children (b : K) (l : List K) (a : B → K) (f : B → Path (b::l) → K)
    (p : B × Bool) (q : Path l) :=
  butterfly (factor l b (a p.1)) (f p.1 (false,q)) (f p.1 (true,q)) p.2

omit [CharP K 2] in
theorem topRun (b : K) (l : List K) (a : B → K) (f : B → Path (b::l) → K) :
    let M := fun p : B × Path l => matrix e (factor l b (a p.1))
    CNOT.run (CNOT.embedLayers (top b l).toEmbedding (circuit M)).flatten (encode e _ f) ∘
      child b l = encode e l (children b l a f) := by
  intro M
  funext p
  obtain ⟨⟨d,t⟩,q,i⟩ := p
  have h := congrFun (CNOT.run_embedLayers_equiv (top b l) (circuit M) (encode e _ f)) ((d,q),t,i)
  rw [Function.comp_apply,ButterflyCircuit.run] at h
  refine h.trans ?_
  let c := factor l b (a d)
  let x := f d (false,q)
  let y := f d (true,q)
  change (if t then e y i + (e x i + (matrix e c).mulVec (e y) i)
      else e x i + (matrix e c).mulVec (e y) i) = e (butterfly c x y t) i
  cases t <;> simp [matrixRun,butterfly]

omit [CharP K 2] in
theorem schedule (l : List K) (a : B → K) :
    ∃ L : List (List (CNOT (ArrayWire B l I))), CNOT.ValidLayers L ∧
      L.length = l.length * (Fintype.card I + 1) ∧
      L.flatten.length ≤ l.length * (Fintype.card I + 1) *
        (Fintype.card B * 2 ^ l.length * Fintype.card I) ∧
      ∀ f : B → Path l → K, CNOT.run L.flatten (encode e l f) =
        encode e l (fun d => transform l (a d) (f d)) := by
  induction l generalizing B with
  | nil =>
    refine ⟨[],?_,by simp,by simp,?_⟩
    · intro _ h; cases h
    · intro f; rfl
  | cons b l ih =>
    let a' := fun p : B × Bool => a p.1 + if p.2 then b else 0
    obtain ⟨R,hv,hd,hg,hr⟩ := ih a'
    let M := fun p : B × Path l => matrix e (factor l b (a p.1))
    obtain ⟨ht,dt,gt⟩ := resources M
    let T := CNOT.embedLayers (top b l).toEmbedding (circuit M)
    let S := CNOT.embedLayers (child b l).toEmbedding R
    refine ⟨T ++ S,?_,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact CNOT.embedLayers_valid _ ht _ h
      · exact CNOT.embedLayers_valid _ hv _ h
    · rw [List.length_append,CNOT.embedLayers_depth,CNOT.embedLayers_depth,dt,hd,
        List.length_cons,Nat.succ_mul,add_comm]
    · rw [List.flatten_append,List.length_append,CNOT.embedLayers_gateCount,CNOT.embedLayers_gateCount]
      have hc : Fintype.card (Path l) = 2 ^ l.length := by
        rw [← Nat.card_eq_fintype_card,pathCard]
      rw [Fintype.card_prod,hc] at gt
      rw [Fintype.card_prod,Fintype.card_bool] at hg
      refine (Nat.add_le_add gt hg).trans ?_
      rw [List.length_cons,pow_succ]
      nlinarith [Nat.zero_le ((Fintype.card I+1)*(Fintype.card B * 2^l.length * Fintype.card I))]
    · intro f
      rw [List.flatten_append,CNOT.run_append]
      funext p
      obtain ⟨q,rfl⟩ := (child (B := B) (I := I) b l).surjective p
      have h := CNOT.run_embedLayers_equiv (child b l) R (CNOT.run T.flatten (encode e _ f))
      rw [topRun,hr] at h
      exact congrFun h q

/-- A single choice of offsets and a single in-place gate list work for
all batches and all degree caps, including incomplete interpolation rows. -/
def IsFieldProgram {l : List K} (points : Path l ≃ K)
    (L : List (List (CNOT (ArrayWire B l I)))) : Prop :=
    let s := Fintype.card I
    l.length = s ∧ CNOT.ValidLayers L ∧ L.length = s * (s + 1) ∧
      L.flatten.length ≤ s * (s + 1) * (Fintype.card B * 2 ^ s * s) ∧
      ∀ (P : B → Polynomial K), (∀ d, (P d).natDegree < 2 ^ s) →
        ∃ f : B → Path l → K, (∀ d p, (P d).natDegree < rank l p → f d p = 0) ∧
          CNOT.run L.flatten (encode e l f) =
            encode e l (fun d p => (P d).eval (points p)) ∧
          CNOT.run L.flatten.reverse (encode e l (fun d p => (P d).eval (points p))) =
            encode e l f

theorem fieldEvaluation [Fintype K] (hc : Fintype.card K = 2 ^ Fintype.card I)
    (xs : List I) (hn : xs.Nodup) (hx : xs.length = Fintype.card I) :
    ∃ (l : List K) (points : Path l ≃ K) (L : List (List (CNOT (ArrayWire B l I)))),
      IsFieldProgram e points L := by
  let s := Fintype.card I
  let l := basisList e xs
  have hl : l.length = s := by simp [l,basisList,hx,s]
  obtain ⟨points,ht⟩ := fieldTable hc l hl (basisList_good e xs hn)
  obtain ⟨L,hv,hd,hg,hr⟩ := schedule e l (fun _ : B => 0)
  rw [hl] at hd hg
  refine ⟨l,points,L,hl,hv,hd,hg,fun P hp => ?_⟩
  choose f hf using fun d => ht (P d) (hp d)
  have he : (fun d => transform l 0 (f d)) = fun d p => (P d).eval (points p) :=
    funext fun d => funext (hf d).2.1
  have hw := hr f
  rw [he] at hw
  exact ⟨f,fun d => (hf d).1,hw,by rw [← hw,CNOT.run_reverse_run]⟩

end
end QLDPCEncoding.AdditiveFFT
