import QLDPCEncoding.SeedInverseRead
import QLDPCEncoding.AddressProgram
import QLDPCEncoding.ScannedExtension

namespace QLDPCEncoding.AddressLevel
open FreeSeed FreeSeed.Arithmetic ExpandingTowerLevel

/-- The top-level extension receives the order of its quotient as
scale. For a seed, scale is its own order. -/
structure Built (I : Type) where
  level : AddressLevel I
  meter : Meter level
  setup : ℕ
  scale : ℕ
  le_size : scale ≤ level.n
  depth : ℕ
  enumeration : GroupEnumeration level depth

namespace Recipe
variable {I : Type} {r : ℕ} (order : Fin r ≃ I) (g : I → Fixed) (one : Fixed)
    (s : ℕ) (xs : List Record) (rows : List (List ℕ)) (hp : 0 < xs.length)

def seedCalls (n h d : ℕ) :=
  let read := 9*h*(d*(h+2)+1) + (n*(9*h+2)+1)
  read + productCost n + inverseCost n + (2*n+2)

def inputSize := dataWidth ((List.finRange r).map (fun i => g (order i))) one

def rawIndex (f : Fixed) : Counted ℕ := do
  let z ← record s f
  locate z xs

def readIndex (f : Fixed) : Counted (Fin xs.length) := do
  let i ← rawIndex s xs f
  (⟨offset hp i,2*xs.length+2⟩ : Counted _)

theorem rawIndex_work {d : ℕ} (f : Fixed) (h : width f ≤ d) :
    (rawIndex s xs f).work ≤ 9*(words s).length*(d*((words s).length+2)+1) +
      (xs.length*(9*(words s).length+2)+1) := by
  have hs : s ≤ (words s).length := by
    have := length_words s
    have : s < 2^s := Nat.lt_two_pow_self
    omega
  have hl : (record s f).value.length = 9*(words s).length := by
    have he := length_pack s (unpack s [])
    simpa [record,pack] using he
  rw [rawIndex,Counted.bind_work]
  apply (Nat.add_le_add (record_work s f) (locate_work _ _)).trans
  rw [hl]
  gcongr

def initialMeter : Meter (initial g one s xs rows hp) where
  bound := seedCalls xs.length (words s).length (inputSize order g one)
  mul i j := do
    let z ← productRead rows i j
    (⟨offset hp z,2*xs.length+2⟩ : Counted _)
  inv i := do
    let e ← rawIndex s xs one
    let z ← inverseRead rows e i
    return z.getD i
  label p := readIndex s xs hp (if p.1 then g p.2 else one)
  mul_spec i j := by
    obtain ⟨he,hb⟩ := productRead_spec rows i j
    simp only [Counted.bind_value,Counted.bind_work,he,seedCalls]
    exact ⟨rfl,by omega⟩
  inv_spec i := by
    have h := rawIndex_work s xs one
      (show width one ≤ inputSize order g one from Nat.le_add_left _ _)
    have hl : (rawIndex s xs one).value ≤ xs.length := locate_bound _ _
    obtain ⟨he,hb⟩ := inverseRead_spec rows _ i hl
    simp only [Counted.bind_value,Counted.bind_work,Counted.pure_work,Counted.pure_value,he,seedCalls]
    exact ⟨rfl,by omega⟩
  label_spec p := by
    refine ⟨by rcases p with ⟨b,i⟩; cases b <;> rfl,?_⟩
    have h : width (if p.1 then g p.2 else one) ≤ inputSize order g one := by
      unfold inputSize dataWidth
      split
      · apply le_trans _ (Nat.le_add_right _ _)
        apply List.single_le_sum (fun _ _ => Nat.zero_le _)
        apply List.mem_map_of_mem
        exact List.mem_map.mpr ⟨order.symm p.2,List.mem_finRange _,by simp⟩
      · exact Nat.le_add_left _ _
    have hh := rawIndex_work s xs _ h
    simp only [readIndex,Counted.bind_work,seedCalls]
    omega

def initialDigits : GroupEnumeration (initial g one s xs rows hp) 0 :=
  ⟨⟨fun w x => ⟨TailEvaluation.digits w x.val,w⟩,fun w _ x =>
    ⟨rfl,by change w ≤ digitBudget 0 w; unfold digitBudget; nlinarith⟩⟩,
    ⟨List.finRange xs.length,xs.length⟩,(List.map_id _).symm,
    fun w _ => Nat.le_mul_of_pos_right _ (by positivity)⟩

end Recipe
end QLDPCEncoding.AddressLevel
