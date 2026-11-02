import FaltingsRROriginalQuotientH0TmulOriginal07Check

run_cmd do
  let names : Array Lean.Name := #[
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalQuotientH0_tmul,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalQuotientH0_tmul_original]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    unless (← Lean.getEnv).contains n do
      throwError "Missing exact original quotient pure-tensor normalization: {n}"
    let axioms ← Lean.collectAxioms n
    Lean.logInfo m!"{n}: {axioms.toList}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Nonstandard axiom in original quotient pure-tensor normalization: {ax}"
