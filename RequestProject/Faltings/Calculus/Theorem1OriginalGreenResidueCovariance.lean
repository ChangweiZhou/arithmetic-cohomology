import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
import RequestProject.Faltings.Calculus.M5ActualChartDiagonalGreen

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

local instance originalGreenResiduePointTopology :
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

/-- An arbitrary other genuine analytic frame chart through the pole.
The only hypothesis is that the chosen point lies in BOTH chart
domains, as witnessed by membership in the transition source.
There is NO hypothesis supplying a target Green residue limit.

The local chart transformation is the one already constructed by
`complexFibreLineFrameChart`. -/
theorem originalGreenResidue_actualChart_change
    (j : ComplexFibreLineFrameChartIndex C σ
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hz :
      complexFibreCutoffLogChartPole C σ hSmooth q ∈
        (m5ActualCurveTransition C σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf)
          (complexFibreCanonicalUnitFrameChart C σ q) j).source) :
    let O := SheafOfModules.unit C.X.ringCatSheaf
    let i := complexFibreCanonicalUnitFrameChart C σ q
    let z := complexFibreCutoffLogChartPole C σ hSmooth q
    let f := m5ActualCurveTransition C σ hSmooth O i j
    Tendsto
      (fun w : ℂ =>
        complexFibreMultiplicativeGreen C σ hSmooth FP A hConnected
          q ((complexFibreLineFrameChart C σ hSmooth O i).symm w) /
          ‖f w - f z‖)
      (𝓝[≠] z)
      (𝓝 (Real.exp
        (originalGreenCanonicalResidueLog C σ hSmooth FP A hConnected q -
          Real.log ‖deriv f z‖))) := by
  dsimp only
  let O := SheafOfModules.unit C.X.ringCatSheaf
  let i := complexFibreCanonicalUnitFrameChart C σ q
  let z := complexFibreCutoffLogChartPole C σ hSmooth q
  let f := m5ActualCurveTransition C σ hSmooth O i j
  have hderiv : HasDerivAt f (deriv f z) z :=
    complexFibreFrameTransition_hasDerivAt C σ hSmooth O i j hz
  have hne : deriv f z ≠ 0 :=
    complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O i j hz
  have hLeading :
      Tendsto
        (fun w : ℂ =>
          complexFibreMultiplicativeGreen C σ hSmooth FP A hConnected
            q ((complexFibreLineFrameChart C σ hSmooth O i).symm w) /
            ‖w - z‖)
        (𝓝[≠] z)
        (𝓝 (Real.exp
          (originalGreenCanonicalResidueLog C σ hSmooth FP A hConnected q))) := by
    simpa only [O, i, z, originalGreenCanonicalResidueLog] using
      (complexFibreMultiplicativeGreen_ratio_limit
        C σ hSmooth FP A hConnected q)
  exact greenDiagonalCoefficient_hasDerivAt_change
    f z (deriv f z) hderiv hne
    (fun w : ℂ =>
      complexFibreMultiplicativeGreen C σ hSmooth FP A hConnected
        q ((complexFibreLineFrameChart C σ hSmooth O i).symm w))
    (originalGreenCanonicalResidueLog C σ hSmooth FP A hConnected q)
    hLeading

end ArithCoh.Faltings.Calculus
