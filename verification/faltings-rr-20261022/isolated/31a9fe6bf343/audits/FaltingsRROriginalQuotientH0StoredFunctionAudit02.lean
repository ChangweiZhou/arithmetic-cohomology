import FaltingsRROriginalQuotientH0StoredFunctionApplication01

run_cmd do
  let n := Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0StoredFunctionApplication01
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_support_apply
  unless (← Lean.getEnv).contains n do
    throwError "Missing exact original quotient H0 normalization owner"
  let axioms ← Lean.collectAxioms n
  Lean.logInfo m!"{n}: {axioms.toList}"
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Nonstandard axiom in original quotient H0 normalization: {ax}"
