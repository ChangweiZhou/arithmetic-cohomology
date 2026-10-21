import FaltingsRRVerticalLiteralRowFirstApplication
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut found := 0
  for (name, _) in env.constants.toList do
    if name.toString.endsWith ".directVerticalOriginalRow_shortExact" ||
        name.toString.endsWith ".literalVerticalFiveMapFirstApplication" then
      found := found + 1
      let axioms ← Lean.collectAxioms name
      logInfo m!"{name}: {axioms}"
      unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
        throwError m!"Nonstandard axiom in {name}: {axioms}"
  unless found == 2 do
    throwError m!"Expected exactly two audited declarations, found {found}"
