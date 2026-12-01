import QLDPCEncoding
import Lean.Util.CollectAxioms

open QLDPCEncoding

/- A complete one-bit truth table checks both branches of the alternating
   physical bank schedule with arbitrary occupied target and work bits. -/
private def oneBitLayer : SparseLayers (Fin 1) (Fin 1) :=
  [Matching.ofEquiv (Equiv.refl (Fin 1))]

example : ∀ x y a b : Bits (Fin 1),
    CNOTProgram.run (CNOTProgram.inverseAdder oneBitLayer oneBitLayer 2) (x, y, a, b) =
      (x, y + x, a, b) := by decide

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let root : Name := `QLDPCEncoding
  let mainTheorem : Name := `QLDPCEncoding.CongruenceSeed.SLThreeAddress.exists_countedCompiledNativeFamily
  unless (← getEnv).contains mainTheorem do
    throwError "Main encoding theorem {mainTheorem} is missing."
  let mut audited : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    if root.isPrefixOf name then
      let axioms ← collectAxioms name
      let extra := axioms.filter (fun dependency => !allowed.contains dependency)
      unless extra.isEmpty do
        throwError "{name} uses unexpected axioms {extra}"
      audited := audited + 1
  if audited = 0 then
    throwError "No declarations found in {root}."
  logInfo m!"Audited {audited} declarations in {root}."
