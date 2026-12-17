import QLDPCEncoding.BlockPeriod

namespace QLDPCEncoding.FastLine
open TailProjection DegreeCorrection AddressBlocks
variable {I G X : Type} {r : ℕ}

abbrev Terms (I G : Type) := List (TranslationTerm I I G)
abbrev Generator (I G : Type) := Terms I G → Option (TailImage (I × G))

/-- A recursive call is made on the projected translations. At the
bottom level the quotient has an explicit period bound instead. -/
inductive Call (I X : Type) where
  | seed (bound : ℕ)
  | recurse (run : Generator I X)

def Call.apply [DecidableEq I] [DecidableEq X] (rows : Fin r ≃ I) (p : G → X)
    (ts : Terms I G) (result : KernelPair I G (I × X)) : Call I X → Option (TailImage (I × G))
  | .seed bound => some (result.1 (Nat.log 2 bound))
  | .recurse run => (run (down rows p ts)).map result.2

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Group X]

def Correct (run : Generator I X) (cost : Terms I X → Cost) : Prop :=
  ∀ (ts : Terms I X) (M : (Matrix I I (MonoidAlgebra Bit X))ˣ),
    IsPGroup 2 X → reduce I X M.val = 1 → ts.Perm (translationTerms M.val) →
    ∃ c, run ts = some c ∧ Issued c (regularLine (M⁻¹).val) (cost ts)

def Call.Valid (cost : Terms I X → Cost) : Call I X → Prop
  | .seed bound => SeedPeriods X bound
  | .recurse run => Correct run cost

def Call.trial (cost : Terms I X → Cost) (rows : Fin r ≃ I) (p : G → X) (ts : Terms I G)
    (n q z : ℕ) (u : Cost) : Call I X → Cost
  | .seed bound => u.power n (2^Nat.log 2 bound*z)
  | .recurse _ =>
    let b := cost (down rows p ts)
    let v : Cost := ⟨q*b.gates,b.depth,q*b.work⟩
    ((v.thenDo u n).power n z).thenDo v n

variable [Group G] [Fintype G] [DecidableEq G] {K : Type} [Group K] [Fintype K]
  (p : G →* X) (f : X × K ≃ G) (hp : ∀ x, p (f x) = x.1)

include hp in
theorem Call.issue (hf : RightCoordinates (AddressBlocks.rows I f))
    (rows : Fin r ≃ I) (ts : Terms I G) (M : (Matrix I I (MonoidAlgebra Bit G))ˣ)
    (hG : IsPGroup 2 G) (hu : reduce I G M.val = 1) (ht : ts.Perm (translationTerms M.val))
    (result : KernelPair I G (I × X)) (n z : ℕ) (u l w : Cost)
    (a : Call I X) (cost : Terms I X → Cost) (ha : a.Valid cost) :
    let D := reduce (I × X) K (block (AddressBlocks.rows I f) M.val)
    (∀ j : ℕ, D ^ (2 ^ j : ℕ) = 1 → Issued (result.1 j) (regularLine (M⁻¹).val)
      (correctionCost n u l (u.power n (2^j*z)) w)) →
    (∀ (B : Matrix (I × X) (I × X) Bit) (c : Cost) (s : TailImage (I × X)),
      D * B = 1 → Issued s B.mulVecLin c →
      let v : Cost := ⟨Fintype.card K*c.gates,c.depth,Fintype.card K*c.work⟩
      Issued (result.2 s) (regularLine (M⁻¹).val)
        (correctionCost n u l (((v.thenDo u n).power n z).thenDo v n) w)) →
    ∃ c, a.apply rows p ts result = some c ∧ Issued c (regularLine (M⁻¹).val)
      (correctionCost n u l (a.trial cost rows p ts n (Fintype.card K) z u) w) := by
  intro D first next
  have hm := normalized p M hu
  cases a with
  | seed bound =>
    have hs : SeedPeriods X bound := ha
    exact ⟨_,rfl,first _ (quotientPower p f hp M _ (periodAt hs _ hm))⟩
  | recurse run =>
    have hsur : Function.Surjective p := fun x => ⟨f (x,1),hp _⟩
    have hc : Correct run cost := ha
    obtain ⟨c,hc,hi⟩ := hc _ _ (hG.of_surjective p hsur) hm (down_perm p rows ts M ht)
    obtain ⟨B,hB,he⟩ := quotientInverse p f hp hf M
    refine ⟨result.2 c,by rw [Call.apply,hc]; rfl,next B _ c hB ?_⟩
    rw [he]
    exact hi

end QLDPCEncoding.FastLine
