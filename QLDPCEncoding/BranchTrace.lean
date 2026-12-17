import QLDPCEncoding.EndpointAssembly
import QLDPCEncoding.TranslationPass

namespace QLDPCEncoding.FastLine.NumericRows

abbrev Port := List Bool → Counted (List Bool)

def portWrite (w n : ℕ) (p : Port) (a : NumericRows) :=
  writePairs (w+1) (permutePort (w+1) n p) a.layers

/-- One binary port pass per compiled extension. A recursive step takes the
previous output as its actual lifted input. The index counts coefficient and rank preparation, both tail passes, translation, shifts and port work. -/
inductive BranchTrace (w : ℕ) : ℕ → ℕ → NumericRows → ℕ → Prop
  | base (n j k : ℕ) (a l u out : NumericRows) (p : Port)
      {sc : ℕ} (shared : SharedTrace l u sc)
      {tc : ℕ} (tr : TranslationPass w n a tc)
      (he : (portWrite w n p (seed n a l u j k)).value = words (w+1) out.layers) :
      BranchTrace w 1 n out
        (seedShifts w n a l u j k + (portWrite w n p (seed n a l u j k)).work + (sc+tc))
  | step {level n cost : ℕ} {y : NumericRows} (q k : ℕ) (a l u out : NumericRows) (p : Port)
      {sc : ℕ} (shared : SharedTrace l u sc)
      {tc : ℕ} (tr : TranslationPass w (n*q) a tc)
      (child : BranchTrace w level n y cost)
      (he : (portWrite w (n*q) p (recurse (n*q) a l u (lift n q y) k)).value =
        words (w+1) out.layers) :
      BranchTrace w (level+1) (n*q) out
        (cost + (recursiveShifts w n q a l u y k +
          (portWrite w (n*q) p (recurse (n*q) a l u (lift n q y) k)).work + (sc+tc)))

def Traced (w level n : ℕ) (z : Counted NumericRows) :=
  extent n z.value ≤ 2^w →
    ∃ c, BranchTrace w level n z.value c ∧ c ≤ z.work * recordPrice w

theorem traceSeed {w n j k price : ℕ} {a l u : NumericRows} {p : Port} {z : Counted NumericRows}
    (h : extent n z.value ≤ 2^w →
      Charged w n price p (seed n a l u j k) (seedShifts w n a l u j k) z)
    {support extra : ℕ} (sp : SupportBudget l u support n) (tb : TranslationBudget w n a extra) :
    Traced w 1 n ⟨z.value,(forwardCharge price z).work+(support+extra)⟩ := by
  intro he
  obtain ⟨_,ha,hb⟩ := h he
  obtain ⟨_,tr,tw⟩ := tb
  obtain ⟨sc,shared,hw⟩ := sp
  have hp : sc ≤ support * recordPrice w := by
    apply hw w
    unfold extent at he
    omega
  refine ⟨_,.base n j k a l u z.value p shared tr ha,?_⟩
  dsimp only
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add hb (Nat.add_le_add hp tw)

theorem traceStep {w n q k price level : ℕ} {a l u : NumericRows} {p : Port}
    {z y : Counted NumericRows}
    (child : Traced w level n y) (hs : extent n y.value ≤ extent (n*q) z.value)
    (h : extent (n*q) z.value ≤ 2^w →
      Charged w (n*q) price p (recurse (n*q) a l u (lift n q y.value) k)
        (recursiveShifts w n q a l u y.value k) z)
    {support extra : ℕ} (sp : SupportBudget l u support (n*q)) (tb : TranslationBudget w (n*q) a extra) :
    Traced w (level+1) (n*q) ⟨z.value,y.work+((forwardCharge price z).work+(support+extra))⟩ := by
  intro he
  obtain ⟨c,ht,hc⟩ := child (hs.trans he)
  obtain ⟨_,ha,hb⟩ := h he
  obtain ⟨_,tr,tw⟩ := tb
  obtain ⟨sc,shared,hw⟩ := sp
  have hp : sc ≤ support * recordPrice w := by
    apply hw w
    unfold extent at he
    omega
  refine ⟨_,.step q k a l u z.value p shared tr ht ha,?_⟩
  dsimp only
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add hc (Nat.add_le_add hb (Nat.add_le_add hp tw))

end QLDPCEncoding.FastLine.NumericRows
