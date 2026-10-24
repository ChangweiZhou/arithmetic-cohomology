import FaltingsPrimeHorizontalField
import FaltingsPrimeHorizontalSplit
import FaltingsPrimeHorizontalOriginalPoints
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.coordinateAlgebra,
    ``ArithCoh.Faltings.RiemannRochConstruction.coordinateFinite,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinate_flat,
    ``ArithCoh.Faltings.RiemannRochConstruction.coordinateFlat,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinate_denominators,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_isDomain,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_finite,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_field,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericField_separable,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalAffine_overBase,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericScheme,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericAffineIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericAffineIso_structure,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericAffineIso_divisor,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericInclusion,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericInclusion_structure,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalGenericInclusion_arithmetic,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalPointIndex,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalPointIndex_finite,
    Lean.mkPrivateNameCore `FaltingsPrimeHorizontalSplit `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalResidueEquiv,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinateSplit,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinate,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalEmbedding,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinate_one_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinate_tmul_one,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinate_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalCoordinateSplit_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalEmbedding_injective,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalSpectrumSplit,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalSpectrumSplit_component,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalComplexScheme,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalPullbackSplit,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalComplexPoint,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalPullbackSplit_component,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalComplexPoint_fst,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalComplexPoint_snd,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalComplexPoint_injective,
    ``ArithCoh.Faltings.RiemannRochConstruction.genericField,
    ``ArithCoh.Faltings.RiemannRochConstruction.genericFinite,
    ``ArithCoh.Faltings.RiemannRochConstruction.genericSeparable,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexScheme,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexAffineIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexAffineIso_fst,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexAffineIso_snd,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexInclusion,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexInclusion_base,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexInclusion_generic,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexInclusion_arithmetic,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalSupportSplit,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint_component] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original prime-horizontal declaration is missing: {name}"
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
