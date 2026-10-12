module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtSerreDeterminant
public import RequestProject.SerreLambda.ArithmeticSerreGeometricModelDeterminant
public import RequestProject.SerreLambda.IntegralCoverDeterminant

/-!
# Geometric S6 residue trace on the ACTUAL original Yoneda top-Ext finite model

The preceding source compared the S6 integral Serre determinant with
the determinant of the original top-Ext coefficient sheaf by
functorial transport. Here we construct the precise FINITE-MODEL
CHAIN MAP which produces that comparison.

The original source model P and old target model Q are the actual
S4 finite-projective models of the original Hodge and S6 Serre
coefficient sheaves. The new target T is the actual S4
finite-projective model of the original Yoneda top-Ext coefficient
sheaf. The sheaf isomorphism fixes the ORIGINAL smart-Cech
quasi-isomorphism Q.toC -> T.toC. The existing projective
model-comparison machinery lifts this original map to a genuine
TwoTermHom Q.d -> T.d.

Compose that lifted map with the independently constructed
S6 geometric residue-trace inverse
  DRR.dualD P.d -> Q.d.
This constructs a real chain map into the original top-Ext
target model, with actual differential and whole H1 cokernel.
The native cone determinant of this composite equals the
already fixed S6 trace determinant carried into that model.
The equality uses TWO-TERM DETERMINANT COMPOSITION, not an
assumed comparison scalar or Picard-class equality.

This preserves chosen-embedding trace normalization and does
NOT prove its independence of another projective embedding, the
canonical general-genus Mumford section or Quillen norms.

No Lean or axiom audit run; candidate proof source only.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The SAME original S4 Hodge model on the given curve. -/
abbrev originalTopExtTraceSourceModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL

/-- The SAME old S6 target model; no alternate trace carrier. -/
abbrev originalTopExtTraceOldTargetModel :=
  arithmeticSerreTargetFiniteModel C L hL

/-- The actual finite S4 model of the NEW geometric top-Ext
Serre coefficient sheaf, with its original Cech differential. -/
abbrev originalTopExtTraceNewTargetModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (arithmeticOriginalTopExtSerreTarget C hL)
    (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL)

/-- The true map between the two actual original S4 target finite
models, LIFTED over the ORIGINAL coefficient sheaf comparison
using the old model-comparison theorem. -/
def arithmeticOriginalTopExtSerreTargetModelMap :
    TwoTermHom (originalTopExtTraceOldTargetModel C L hL).d
      (originalTopExtTraceNewTargetModel C L hL).d :=
  modelComparisonAlong
    (originalTopExtTraceOldTargetModel C L hL)
    (originalTopExtTraceNewTargetModel C L hL)
    (arithmeticOriginalTopExtSerreCechComparison C L hL)

/-- Quasi-isomorphism of that exact original model comparison,
derived from the ACTUAL underlying sheaf isomorphism and the
existing S4 finite-projective model quasi-isomorphisms. -/
theorem arithmeticOriginalTopExtSerreTargetModelMap_isQuasiIso :
    IsQuasiIso (arithmeticOriginalTopExtSerreTargetModelMap C L hL) :=
  modelComparisonAlong_isQuasiIso
    (originalTopExtTraceOldTargetModel C L hL)
    (originalTopExtTraceNewTargetModel C L hL)
    (arithmeticOriginalTopExtSerreCechComparison C L hL)
    (arithmeticOriginalTopExtSerreCechComparison_isQuasiIso C L hL)

/-- The ACTUAL S6 geometric trace-induced inverse, transported by
the ORIGINAL finite-model lift to the target built from actual
top-Yoneda-Ext sheaf. The source is STILL the negative dual of
the original Hodge model. -/
def arithmeticOriginalTopExtGeometricModelInverse :
    TwoTermHom
      (DRR.dualD (originalTopExtTraceSourceModel C L hL).d)
      (originalTopExtTraceNewTargetModel C L hL).d :=
  (arithmeticOriginalTopExtSerreTargetModelMap C L hL).comp
    (arithmeticSerreGeometricModelInverse C L hL
      (originalTopExtTraceSourceModel C L hL)
      (originalTopExtTraceOldTargetModel C L hL))

/-- The original geometric trace inverse remains a true
quasi-isomorphism of the FULL original finite complexes,
including the torsion in their degree-one cokernel. -/
theorem arithmeticOriginalTopExtGeometricModelInverse_isQuasiIso :
    IsQuasiIso (arithmeticOriginalTopExtGeometricModelInverse C L hL) :=
  (arithmeticOriginalTopExtSerreTargetModelMap_isQuasiIso C L hL).comp
    (arithmeticSerreGeometricModelInverse_isQuasiIso C L hL
      (originalTopExtTraceSourceModel C L hL)
      (originalTopExtTraceOldTargetModel C L hL))

/-- The ACTUAL original geometric trace, in the forward
direction, on the independently built original Yoneda top-Ext
finite model. First lift the inverse of the original sheaf
comparison from the genuine top-Ext Čech complex back to
the old S6 coefficient Čech complex, then apply the original
geometric residue trace. No new analytic/abstract trace is
introduced. -/
def arithmeticOriginalTopExtGeometricModelTrace :
    TwoTermHom (originalTopExtTraceNewTargetModel C L hL).d
      (DRR.dualD (originalTopExtTraceSourceModel C L hL).d) :=
  (arithmeticSerreGeometricModelTrace C L hL
    (originalTopExtTraceSourceModel C L hL)
    (originalTopExtTraceOldTargetModel C L hL)).comp
      (modelComparisonAlong
        (originalTopExtTraceNewTargetModel C L hL)
        (originalTopExtTraceOldTargetModel C L hL)
        (arithmeticOriginalTopExtSerreCechComparisonInverse C L hL))

/-- The forward geometric S6 residue trace on the NEW actual
top-Ext target remains a quasi-isomorphism of the entire
finite-model complexes, including full H1 cokernel. It is
the original S6 trace composed with the genuine inverse
coefficient sheaf isomorphism at S4 model level. -/
theorem arithmeticOriginalTopExtGeometricModelTrace_isQuasiIso :
    IsQuasiIso (arithmeticOriginalTopExtGeometricModelTrace C L hL) :=
  (arithmeticSerreGeometricModelTrace_isQuasiIso C L hL
    (originalTopExtTraceSourceModel C L hL)
    (originalTopExtTraceOldTargetModel C L hL)).comp
      (modelComparisonAlong_isQuasiIso
        (originalTopExtTraceNewTargetModel C L hL)
        (originalTopExtTraceOldTargetModel C L hL)
        (arithmeticOriginalTopExtSerreCechComparisonInverse C L hL)
        (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
          (arithmeticOriginalTopExtSerreTargetIso C hL).symm))

/-- The original geometric residue trace gives an INTEGRAL
determinant comparison into the new ORIGINAL Yoneda top-Ext
target, by the actual cone determinant of the composite
finite-model chain map, not by assigning a line scalar. -/
def arithmeticOriginalTopExtGeometricModelDeterminant :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
      arithmeticOriginalTopExtSerreLambdaLine C L hL := by
  let P := originalTopExtTraceSourceModel C L hL
  let T := originalTopExtTraceNewTargetModel C L hL
  let p0 := integralDeterminantData (𝓞 K) K P.P0
  let p1 := integralDeterminantData (𝓞 K) K P.P1
  let t0 := integralDeterminantData (𝓞 K) K T.P0
  let t1 := integralDeterminantData (𝓞 K) K T.P1
  exact (integralDualDeterminant p0 p1 P.d).trans
    (twoTermDetTransport p1.dual p0.dual t0 t1
      (arithmeticOriginalTopExtGeometricModelInverse C L hL)
      (arithmeticOriginalTopExtGeometricModelInverse_isQuasiIso C L hL))

/-- The direct cone determinant of the ORIGINAL S6 geometric
residue trace followed by the TRUE finite Ext/omega sheaf map
equals the separately defined S6 integral determinant transport.
This is the missing CHAIN-LEVEL normalization bridge; no
geometric Mumford/Deligne isomorphism is postulated. -/
theorem arithmeticOriginalTopExtGeometricModelDeterminant_eq_SERRE :
    arithmeticOriginalTopExtGeometricModelDeterminant C L hL =
      SERRE_lambda_originalTopExt C L hL := by
  let P := originalTopExtTraceSourceModel C L hL
  let Q := originalTopExtTraceOldTargetModel C L hL
  let T := originalTopExtTraceNewTargetModel C L hL
  let p0 := integralDeterminantData (𝓞 K) K P.P0
  let p1 := integralDeterminantData (𝓞 K) K P.P1
  let q0 := integralDeterminantData (𝓞 K) K Q.P0
  let q1 := integralDeterminantData (𝓞 K) K Q.P1
  let t0 := integralDeterminantData (𝓞 K) K T.P0
  let t1 := integralDeterminantData (𝓞 K) K T.P1
  let f := arithmeticSerreGeometricModelInverse C L hL P Q
  let g := arithmeticOriginalTopExtSerreTargetModelMap C L hL
  let hf := arithmeticSerreGeometricModelInverse_isQuasiIso C L hL P Q
  let hg := arithmeticOriginalTopExtSerreTargetModelMap_isQuasiIso C L hL
  change (integralDualDeterminant p0 p1 P.d).trans
      (twoTermDetTransport p1.dual p0.dual t0 t1 (g.comp f) (hg.comp hf)) =
        SERRE_lambda_originalTopExt C L hL
  rw [twoTermDetTransport_comp p1.dual p0.dual q0 q1 t0 t1 f g hf hg]
  rw [← LinearEquiv.trans_assoc]
  change (arithmeticSerreLambdaGeometricOnModels C L hL P Q p0 p1 q0 q1).trans
    (modelDeterminantAlong Q T q0 q1 t0 t1
      (arithmeticOriginalTopExtSerreCechComparison C L hL)
      (arithmeticOriginalTopExtSerreCechComparison_isQuasiIso C L hL)) =
        SERRE_lambda_originalTopExt C L hL
  rw [← SERRE_lambda_eq_recomputed_geometric C L hL]
  rfl

end ArithCoh.SerreLambda
