import QLDPCEncoding.ExtensionWidth

namespace QLDPCEncoding.AddressLevel
open FreeSeed FreeSeed.Arithmetic ExpandingTowerLevel BinaryKernelElimination

def Built.step {I C : Type} {a c : ℕ} (Z : Built I) (k j m : ℕ)
    (u : Fin a ≃ AmplifiedSeedLabel I k) (w : Fin c ≃ C)
    (P : Matrix C (AmplifiedSeedLabel I k) Bit) :
    Built (Bool × Fin (m+1) × WalkPowerLabel (Bool × Bool × AmplifiedSeedLabel I k) j) :=
  let M := Z.meter.paired k 95
  let G := Z.enumeration.paired k 95
  let prep := M.prepare u w P G
  { level := ((Z.level.paired k 95).extend u w P).paired j m
    meter := (M.usePrepared u w P G prep.value (M.prepare_spec u w P G).1).paired j m
    setup := Z.setup + prep.work
    scale := Z.level.n
    le_size := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    depth := Z.depth+1
    enumeration := ((Z.enumeration.paired k 95).extend u w P).paired j m }

namespace Recipe
variable {I : Type}

def build (t : ℕ) {I : Type} : Recipe I → Option (Built I)
  | .base order g one =>
    match fromLevel ((List.finRange _).map (fun i => g (order i))) one t with
    | none => none
    | some z =>
      if hp : 0 < z.value.1.length then
        some ⟨initial g one (t+2) z.value.1 z.value.2 hp,
          initialMeter order g one (t+2) z.value.1 z.value.2 hp,z.work,z.value.1.length,le_rfl,0,initialDigits g one (t+2) z.value.1 z.value.2 hp⟩
      else none
  | .next p k j m u w P => (build t p).map fun Z => Z.step k j m u w P

theorem build_depth (R : Recipe I) {t : ℕ} {Z : Built I} (hz : R.build t = some Z) :
    Z.depth = R.height := by
  induction R with
  | base order g one =>
    rw [build] at hz
    split at hz
    · contradiction
    · split at hz
      · cases hz; rfl
      · contradiction
  | next p k j m u w P ih =>
    rw [build] at hz
    obtain ⟨Y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact congrArg Nat.succ (ih hy)

def run (t : ℕ) (R : Recipe I) := (R.build t).map Built.level

def seedBound (r d n : ℕ) :=
  let h := n+2
  (r+1)*(9*h*(d*(h+2)+1)) +
    (n*(roundBudget n r h+(n+n+1)) + n*(n*(scanBudget h + (n*(9*h+2)+1)))) +
    seedCalls n h d

def nextBound (a c k j h n b : ℕ) :=
  b + Meter.prepCost (a*n) (2*(c*n)) (2^(k+1)*b) h n +
    2^(j+1)*Meter.scannedBound h (a*n) (a*n) (a*n+n) n (2^(k+1)*b)

def limit {I : Type} : Recipe I → ℕ → ℕ
  | @base _ r order g one => seedBound r (inputSize order g one)
  | @next _ _ a c p k j _ _ _ _ => fun n => nextBound a c k j p.height n (p.limit n)

def Bounded (R : Recipe I) (t : ℕ) (B : AddressLevel I) : Prop :=
  ∃ Z, R.build t = some Z ∧ Z.level = B ∧
    (0 < R.height → 2^Z.scale ≤ B.n) ∧
    ∀ n, Z.scale ≤ n → Z.setup + Z.meter.bound ≤ R.limit n

theorem Bounded.next {C : Type} {a c t : ℕ} {R : Recipe I} {B : AddressLevel I}
    (h : R.Bounded t B) (k j m : ℕ) (u : Fin a ≃ AmplifiedSeedLabel I k)
    (w : Fin c ≃ C) (P : Matrix C (AmplifiedSeedLabel I k) Bit) (ha : 2*c+1 ≤ a) :
    (R.next k j m u w P).Bounded t (((B.paired k 95).extend u w P).paired j m) := by
  obtain ⟨Z,hZ,rfl,_,hw⟩ := h
  refine ⟨Z.step k j m u w P,by rw [build,hZ]; rfl,rfl,
    fun _ => extend_lower (Z.level.paired k 95) u w P ha,fun n hn => ?_⟩
  change Z.level.n ≤ n at hn
  have hp := hw n (Z.le_size.trans hn)
  have hs : Z.setup ≤ R.limit n := by omega
  have hm : Z.meter.bound ≤ R.limit n := by omega
  let M := Z.meter.paired k 95
  have hd := Meter.dimension (B := Z.level.paired k 95) u w P
  have hsize : (Z.level.paired k 95).n ≤ n := hn
  rw [limit]
  apply Nat.add_le_add (Nat.add_le_add hs ((M.prepare_spec u w P (Z.enumeration.paired k 95)).2.trans ?_)) ?_
  · unfold Meter.prepCost Meter.compareCost digitBudget scanRowBudget accessBudget
      BinaryAddress.readBudget Meter.catalogCost scanCost
    simp only [M,Meter.paired,paired,build_depth R hZ]
    gcongr
  · let G := Z.enumeration.paired k 95
    change 2^(j+1)*(M.usePrepared u w P G (M.prepare u w P G).value
      (M.prepare_spec u w P G).1).bound ≤ _
    rw [Meter.usePrepared_bound,build_depth R hZ]
    change 2^(j+1)*Meter.scannedBound _ _ _ _ _ (2^(k+1)*Z.meter.bound) ≤ _
    unfold Meter.scannedBound Meter.rowCost Meter.cellBudget BinaryAddress.readBudget
      GroupEnumeration.keyBudget digitBudget scanCost
    have hh := hd.trans (Nat.mul_le_mul_left a hsize)
    gcongr

end Recipe
end QLDPCEncoding.AddressLevel
