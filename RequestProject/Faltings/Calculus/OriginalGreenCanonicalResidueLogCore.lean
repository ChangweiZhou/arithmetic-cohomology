/- exact original Green residue-log definition prefix.
Not a new canonical metric, and not a covariance theorem replacement. -/
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Faltings 1984, Theorem 1(iii): original Green residue chart covariance

The actual normalized multiplicative Green function was constructed
in `ComplexFibreMultiplicativeGreen`, with its positive logarithmic
ratio limit in the original canonical point chart.

The earlier `M5ActualChartDiagonalGreen` proves that a positive
leading Green coefficient transforms under an ACTUAL complex
curve-chart transition by the inverse modulus of its derivative.
Its M5-specific theorem still required an externally supplied
leading coefficient for a separately supplied spectral Green kernel.

Here that leading coefficient is no longer a hypothesis:
we insert the already proved ratio limit for the ORIGINAL Green
function. Thus the actual residue coefficient transforms on
overlapping original analytic charts as

    rho_target = rho_canonical - log |transition'(pole)|.

This is the intrinsic cotangent/tangent-frame transformation
required to glue the local Green norm of O(P)|P; it does not
construct that sheaf metric or prove the actual DRR determinant
insertion isometry. The canonical-measure identification, global
fibre gluing, theta descent, and GAGA remain separate gates.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance originalGreenResidueLogCorePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (FP : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

/-- The source-created Green leading coefficient, in the ORIGINAL
canonical local chart at q. This is a DEFINITION from the actual
normalized logarithmic Green potential's computed regular part. -/
noncomputable def originalGreenCanonicalResidueLog : ℝ :=
  -((complexFibreLogRegularPart C σ hSmooth FP A hConnected q).val q).re


#print axioms originalGreenCanonicalResidueLog

end ArithCoh.Faltings.Calculus
