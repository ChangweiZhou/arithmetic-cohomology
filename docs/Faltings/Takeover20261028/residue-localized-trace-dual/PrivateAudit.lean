import FaltingsRRActualResidueDiagonalContent
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalNativePrincipal_traceDual
#check ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalNativePrincipal_traceDual
run_cmd do
  let env ← Lean.getEnv
  let targets := ["artinianIdeal_eq_top_of_faithful", "diagonalContent_eq_top", "diagonal_in_leftTensorRange", "diagonal_has_orderCoefficients", "diagonalCoefficients_primitive", "diagonalCoefficients_eq_traceDual", "diagonalContent_span_traceDual", "diagonalContent_uniformizerPower", "diagonalCoefficients_jacobian_mem", "diagonalContent_nonzeroScalar", "localizedDiagonal_content_eq_top", "diagonalCoefficients_map_eq_traceDual", "localizedDiagonal_traceDual", "finiteOrderNative_compatibleBasis", "localizedPrincipal_traceDual", "polynomialPrincipal_traceDual", "actualNativeOrder_compatibleBasis"]
  for (n, _) in env.constants.toList do
    if targets.any (fun t => n.toString.endsWith ("." ++ t)) then
      Lean.Elab.Command.elabCommand (← `(#print axioms $(Lean.mkIdent n)))
