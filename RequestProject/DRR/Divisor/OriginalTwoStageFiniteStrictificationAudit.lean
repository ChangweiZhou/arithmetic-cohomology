import RequestProject.DRR.Divisor.OriginalTwoOrderFinitePublishedTriangle
import RequestProject.DRR.Divisor.OriginalTwoStageFinitePublishedComparison
import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteTowerComparison
import RequestProject.DRR.Divisor.OriginalTwoStageFiniteComparison

/-!
# DRR Round 24: actual compatible finite 2-stage original S6 tower / published maps

NOT AN EXECUTED CERTIFICATION. These transitive `#print axioms`
commands record the *concrete original finite-projective proof frontier*:
- the double Cartier kernel S6 finite model, with genuine H1;
- the first and second staged finite extensions, same original
  degree-one projective module;
- direct total-supported finite extension from SAME kernel model;
- actual degreewise S6 augmentations and their original equalities;
- staged/direct comparison and kernel-relative chain homotopy;
- original E/F kernel sheaf swap lifted to finite source models;
- E/F and F/E ambient finite model comparison, WITH kernel-square
  homotopy and original S6 augmentations;
- staged curveInsertionToModel determinant maps for BOTH steps;
- published per-stage source and target model normalizations;
- equality of the staged TWO-STEP determinant with the
  originally published `arithmeticTwoStageInsertion` for E,F;
- model comparison triangle for both staged ambient orders
  to ONE original published arithmeticLambdaLine of N.

UNPROVED REMAINS:
1. actual quotient-factor `Q_E(N(-F))⊗Q_F(N) ->
   Q_F(N(-E))⊗Q_E(N)` graded permutation sign,
2. a compatible full finite-projective 3x3 source+quotient
   diagram simultaneously realizing both insertion orders,
3. the signed original integral E/F-versus-F/E *published*
   arithmeticTwoStageInsertion equality,
4. global CUBE/VAR and geometric base-change.

NO Lean compilation, kernel axiom printing, or CI executed.
All new declarations are UNCOMPILED source candidates and
may need static API/proof corrections on elaboration.
-/

#print axioms ArithCoh.DRR.Divisor.originalTwoStageKernelFiniteModel
#print axioms ArithCoh.DRR.Divisor.originalTwoStageIntermediateFiniteModel
#print axioms ArithCoh.DRR.Divisor.originalTwoStageAmbientFiniteModel
#print axioms ArithCoh.DRR.Divisor.originalTotalDirectAmbientFiniteModel
#print axioms ArithCoh.DRR.Divisor.originalTwoStageIntermediate_degreeOne
#print axioms ArithCoh.DRR.Divisor.originalTwoStageAmbient_degreeOne
#print axioms ArithCoh.DRR.Divisor.originalTotalDirectAmbient_degreeOne
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteFirstInjection
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteSecondInjection
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteCompositeInjection
#print axioms ArithCoh.DRR.Divisor.originalTotalDirectFiniteInjection
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteFirstAugmentation
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteSecondAugmentation
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteCompositeAugmentation
#print axioms ArithCoh.DRR.Divisor.originalTotalDirectFiniteAugmentation
#print axioms ArithCoh.DRR.Divisor.originalTwoStageAndTotalFiniteAugmentations_agree
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalFiniteComparison
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalFiniteComparison_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalFiniteComparison_augmentationHomotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalFiniteComparison_kernelHomotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalFiniteDeterminant
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderKernelS6Map_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderKernelFiniteComparison
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderKernelFiniteComparison_homotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderKernelFiniteComparison_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderAmbientFiniteComparison_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderFiniteKernelSquareHomotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderAmbientFiniteDeterminant
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFirstFiniteInsertion
#print axioms ArithCoh.DRR.Divisor.originalTwoStageSecondFiniteInsertion
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteInsertion
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFirstFiniteInsertion_targetChange
#print axioms ArithCoh.DRR.Divisor.originalTwoStageSecondFiniteInsertion_sourceChange
#print axioms ArithCoh.DRR.PairingMaps.composeInsertion_modelsChange
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteToPublishedDeterminant
#print axioms ArithCoh.DRR.Divisor.originalTwoStageFiniteInsertion_eq_published
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderFinitePublishedDeterminant_triangle
