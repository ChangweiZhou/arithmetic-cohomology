import FaltingsRelativeCechComplexCompatibility
import FaltingsRelativeConcentratedTermsCompatibility
import FaltingsComplexFibreCanonicalOpenSys
import FaltingsRelativeRectangleOpenSys

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option maxRecDepth 2000

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`FaltingsRelativeCechComplexCompatibility,`FaltingsRelativeConcentratedTermsCompatibility,`FaltingsComplexFibreCanonicalOpenSys,`FaltingsRelativeRectangleOpenSys]
  let names := env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none
  let names := names.mergeSort (fun a b => a.toString ≤ b.toString)
  logInfo m!"AUDITED_DECLARATION_COUNT {names.length}"
  for n in names do
    logInfo m!"AUDIT_DECLARATION {n}"
    elabCommand (← `(#check @$(mkIdent n)))
    elabCommand (← `(#print axioms $(mkIdent n)))
