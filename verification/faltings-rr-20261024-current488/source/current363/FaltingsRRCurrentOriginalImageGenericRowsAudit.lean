import FaltingsOriginalImageGenericRows

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original image generic audit requires ordinary kernel checking"
  for name in [
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageRestriction,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageConnecting,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageJ,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageJsat,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageKfree,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericJ,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericT,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageTensorRange_mem,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageTensorRangeMap,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageTensorRangeMap_injective,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageTensorRangeMap_surjective,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageTensorRangeEquiv,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericJSatEquiv,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericJSat_range,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericFreeProjection_surjective,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericFreeProjection_ker,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageGenericKFreeEquiv,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageInclusion,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageH0_injective,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageH0_exact,
    Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows `ArithCoh.Faltings.RiemannRochConstruction.originalImageH0KernelMap,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageH0KernelEquiv,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageFirstIntegralRow,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageFirstIntegralSection,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageFirstIntegralSplit,
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageFirstGenericSplit] do
    liftIO <| IO.eprintln s!"ORIGINAL_IMAGE_GENERIC_AUDIT TYPE_BEGIN {name}"
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    liftIO <| IO.eprintln s!"ORIGINAL_IMAGE_GENERIC_AUDIT TYPE_RETURNED {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original image generic {name}: {axioms}"
    liftIO <| IO.eprintln s!"ORIGINAL_IMAGE_GENERIC_AUDIT FATAL_GATE_PASSED {name}"
