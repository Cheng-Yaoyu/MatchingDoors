import MatchingDoors
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean`. This checks exported project theorems and definitions. Set
`MATCHING_DOORS_THEOREM_LIST` to write the theorem names for independent checking. -/

open Lean Elab Command

run_cmd
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array String := #[]
  let mut used : Array Name := #[]
  let mut definitions : Nat := 0
  for (name, info) in env.constants.toList do
    if (`MatchingDoors).isPrefixOf name then
      if info.isTheorem || info.isDefinition then
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "{name} depends on {dep}"
          unless used.contains dep do
            used := used.push dep
        if info.isTheorem then
          roots := roots.push name.toString
        else
          definitions := definitions + 1
  if roots.isEmpty then throwError "No project theorems found"
  if let some path ← IO.getEnv "MATCHING_DOORS_THEOREM_LIST" then
    IO.FS.writeFile path (String.intercalate "\n" (roots.qsort (· < ·)).toList ++ "\n")
  logInfo m!"Checked {roots.size} exported project theorems and {definitions} definitions. Axioms used: {allowed.filter used.contains}."
