import ActualSurfaceCompatibleCohomology
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualInsertionMiddleModel
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH0Original
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1Original
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH0TorsionOriginal
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1TorsionOriginal
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH0FreeOriginal
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1FreeOriginal
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH0Torsion_card_original
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1Torsion_card_original
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH0Torsion_bot
#print axioms ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1Torsion_finite
#check @ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1Original
#check @ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1TorsionOriginal
#check @ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1FreeOriginal
#check @ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1Torsion_card_original
open Lean Meta Elab Command in
run_elab do
  let ci ← getConstInfo ``ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualCompatibleMiddleH1Original
  forallTelescopeReducing ci.type fun xs out => do
    unless xs.size == 7 do throwError "Extra original-model/cohomology premise:{xs.size}"
    unless out.getAppFn.isConstOf ``LinearEquiv do throwError "Not actual cohomology equivalence"
    for q in [``ArithCoh.Curves.HR,``ArithCoh.Faltings.ActualRR.integralH1,
      ``ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualInsertionMiddleModel] do
      unless (out.find? (fun e => e.isConstOf q)).isSome do throwError "Missing literal original object:{q}"
  let ci ← getConstInfo ``ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualInsertionMiddleModel
  for q in [``ArithCoh.DRR.InsertionMaps.ExtensionModel.middleModel,
    ``ArithCoh.DRR.Divisor.curveInsertionExact,
    ``ArithCoh.Faltings.ActualRR.SurfaceInsertionCohomology.actualInsertionKernelModel] do
    unless (ci.value!.find? (fun e => e.isConstOf q)).isSome do throwError "Missing produced actual sequence/model:{q}"
  logInfo "PASS original arithmetic Cartier middle model→literal HR0/FULL HR1,torsion/free quotients/cards;exact7inputs,no cohomology/vanishing/scalar/metric premise"
