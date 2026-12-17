import QLDPCEncoding.DigitRows

namespace QLDPCEncoding.AddressLevel.GroupEnumeration
open OrderedNativeChecks OrderedTranslationTerms BitListing
variable {A : Type} {a h r f : ℕ} (Z : Built A) (G : GroupEnumeration Z.level h)
  (labels : Fin a ≃ A) (flip : A → A) (sides : Bool → Bool × Bool)
  (u : Fin r → Bits A) (v : Fin f → Bits A)

def rowSetup (r f n : ℕ) := 8*(r+1)*(f+1)*n

/-- Build the two sectors by iterating the same stored address list,
in the order used by the check matrices. -/
def issue (xs : List Z.level.X) : Counted (List Bool) := do
  let keys ← (⟨enumerate finTwoEquiv ×ˢ (List.finRange r ×ˢ (List.finRange f ×ˢ xs)),
    rowSetup r f xs.length⟩ : Counted _)
  let rs ← Counted.scan keys (Z.meter.row labels flip sides u v)
  layered (G.writeFace labels) (rs.map Prod.snd)

theorem issue_eq :
    let z := issue Z G labels flip sides u v G.scan.value
    let y := GroupDigits.stream labels Z G.toGroupDigits flip
      (checkOrder (Equiv.refl _) (Equiv.refl _) Z.level.order) sides u v
    z.value = y.value ∧ z.work = rowSetup r f Z.level.n + y.work := by
  have he (n : ℕ) : enumerate (Equiv.refl (Fin n)) = List.finRange n := List.map_id _
  have hl : (enumerate Z.level.order).length = Z.level.n := by simp [enumerate]
  simp only [issue,Counted.bind_value,Counted.bind_work,hl,G.scan_eq,
    GroupDigits.stream,Meter.emit,checkOrder,enumerate_prod,he,and_self]

def setupFactor (h r f b : ℕ) :=
  16*(2*h+1) + 8*(r+1)*(f+1) + 8*(b+1)*(r+1)

theorem setup_le {N : ℕ} (hn : Z.level.n ≤ N) (r f b : ℕ) :
    G.scan.work + rowSetup r f Z.level.n + rowSetup b r Z.level.n ≤
      setupFactor h r f b*N*(1+Nat.log 2 N)^2 := by
  let w := Nat.log 2 N + 1
  have he : Z.level.n ≤ 2^w := hn.trans (Nat.lt_pow_succ_log_self (by decide) N).le
  have hsq : (w+3)^2 ≤ 16*(1+Nat.log 2 N)^2 := by unfold w; nlinarith [Nat.zero_le (Nat.log 2 N),Nat.zero_le ((Nat.log 2 N)^2)]
  have ht : Z.level.n ≤ N*(1+Nat.log 2 N)^2 :=
    hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold rowSetup
  refine (Nat.add_le_add (Nat.add_le_add ((G.scan_le w he).trans
    (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ hsq))) (Nat.mul_le_mul_left _ ht))
      (Nat.mul_le_mul_left _ ht)).trans_eq ?_
  unfold setupFactor
  ring

end QLDPCEncoding.AddressLevel.GroupEnumeration
