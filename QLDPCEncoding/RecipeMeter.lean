import QLDPCEncoding.RecipeCompiler
import QLDPCEncoding.ColumnCharge

namespace QLDPCEncoding.AddressLevel
open ExpandingTowerLevel

theorem Built.step_bound {I C : Type} {a c : ℕ} (Z : Built I) (k j m : ℕ)
    (u : Fin a ≃ AmplifiedSeedLabel I k) (w : Fin c ≃ C)
    (P : Matrix C (AmplifiedSeedLabel I k) Bit) :
    Z.meter.bound ≤ (Z.step k j m u w P).meter.bound := by
  let M := Z.meter.paired k 95
  let G := Z.enumeration.paired k 95
  change Z.meter.bound ≤ 2^(j+1)*(M.usePrepared u w P G (M.prepare u w P G).value
    (M.prepare_spec u w P G).1).bound
  rw [Meter.usePrepared_bound]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  have hp : Z.meter.bound ≤ M.bound := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  unfold Meter.scannedBound
  omega

namespace Recipe
variable {I A C : Type} {t : ℕ} {R : Recipe A} {B : AddressLevel A}

def issuedMeter (hr : R.run t = some B) : Meter B :=
  match hz : R.build t with
  | none => by rw [run,hz] at hr; contradiction
  | some z => by
    rw [run,hz] at hr
    have he : z.level = B := Option.some.inj hr
    exact he ▸ z.meter

theorem issuedMeter_bound (hr : R.run t = some B) {Z : Built A} (hz : R.build t = some Z) :
    (issuedMeter hr).bound = Z.meter.bound := by
  unfold issuedMeter
  split
  · rename_i h
    rw [hz] at h
    contradiction
  · rename_i z h
    obtain rfl := Option.some.inj (h.symm.trans hz)
    have e : z.level = B := by rw [run,h] at hr; exact Option.some.inj hr
    subst B
    rfl

theorem issuedMeter_step {a c : ℕ} (k j m : ℕ) (u : Fin a ≃ AmplifiedSeedLabel A k)
    (w : Fin c ≃ C) (P : Matrix C (AmplifiedSeedLabel A k) Bit)
    (ha : R.run t = some B)
    {D : AddressLevel (Bool × Fin (m+1) × WalkPowerLabel (Bool × Bool × AmplifiedSeedLabel A k) j)}
    (hb : (R.next k j m u w P).run t = some D) :
    (issuedMeter ha).bound ≤ (issuedMeter hb).bound := by
  have h := ha
  rw [run] at h
  obtain ⟨Z,hz,_⟩ := Option.map_eq_some_iff.mp h
  have hc : (R.next k j m u w P).build t = some (Z.step k j m u w P) := by
    rw [build,hz]; rfl
  rw [issuedMeter_bound ha hz,issuedMeter_bound hb hc]
  exact Z.step_bound k j m u w P

end Recipe
end QLDPCEncoding.AddressLevel
