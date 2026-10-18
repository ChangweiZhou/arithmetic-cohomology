import RequestProject.Archimedean.ComplexFibreCartierGreenWeight
import RequestProject.RelativeCanonical.CartierGeometricPointDualMetricCoherence
import RequestProject.Archimedean.ComplexFibrePrincipalCartierNorm

/-!
# Actual global-Green Cartier equation change on the original O(p) fibre

Combine the actual principal-chart evaluation of the original scheme point,
the constructed global Green regular part, and its proved analytic covariance
with the independently proved dual sheaf point-fibre coordinate change.

The conclusion is a norm identity on the ORIGINAL pulled-back dual ideal
fibre for every vector, including vectors at the divisor pole.  It is
not just an abstract scalar frame identity.  The positive second metric
coefficient is a local analytic input at the requested chart point.

This is the same-principal-open descent step.  Arbitrary different affine
neighbourhoods require the already constructed common-refinement geometry
and an additional local Green atlas comparison.  The full global smooth
metric is not asserted here.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local instance originalGreenDualChangeTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

variable
  (q : ComplexRationalPoint C σ)
  (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth q)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (ξ : ℂ)
  (hξ : ξ ∈ (complexFibrePrincipalChart C σ hSmooth q W i a hW r).target)
  (t₁ t₂ : ComplexFibreOpenSectionRing C σ W)
  (ht₁ : t₁ ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
  (ht₂ : t₂ ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
  (h₁ : (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r ξ).ker.ideal
    (complexFibrePrincipalCartierOpen C σ hSmooth q W a hW) = Ideal.span {t₁})
  (h₂ : (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r ξ).ker.ideal
    (complexFibrePrincipalCartierOpen C σ hSmooth q W a hW) = Ideal.span {t₂})

include hξ in
/-- All input maps are actual: the curve, principal scheme points, original
Cartier ideal, global Green regular part, and the original dual sheaf.
Equation covariance cancels for every genuine dual-fibre vector.
The point `ξ` must be the retained Green chart pole, since the Green
coefficient is normalized there. -/
theorem complexFibreOriginalGreenDualNorm_equation_independent
    (hpole : ξ = complexFibreCutoffLogChartPole C σ hSmooth q)
    (u : ComplexFibreOpenSectionRing C σ W) (hu : t₂ = u * t₁)
    (z : ℂ)
    (hPos :
      0 < complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        q W i a hW r t₂ z)
    (v : GeometricComplexPointFibre
      (dual (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r ξ).ker.toModules)
      (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r z)) :
    ‖cartierGeometricPointDualCoordinates
        (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r ξ).ker
        (complexFibrePrincipalCartierOpen C σ hSmooth q W a hW)
        t₁ ht₁ h₁
        (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r z)
        (complexFibrePrincipalCartierPoint_range C σ hSmooth q W i a hW r z)
        v‖ *
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        q W i a hW r t₁ z =
    ‖cartierGeometricPointDualCoordinates
        (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r ξ).ker
        (complexFibrePrincipalCartierOpen C σ hSmooth q W a hW)
        t₂ ht₂ h₂
        (complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r z)
        (complexFibrePrincipalCartierPoint_range C σ hSmooth q W i a hW r z)
        v‖ *
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        q W i a hW r t₂ z := by
  let R := complexFibreCartierGreenRegularPartInChart C σ hSmooth P A hConnected q
  let x := complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r ξ
  let y := complexFibrePrincipalCartierPoint C σ hSmooth q W i a hW r z
  let U := complexFibrePrincipalCartierOpen C σ hSmooth q W a hW
  let hp := complexFibrePrincipalCartierPoint_range C σ hSmooth q W i a hW r z
  have hz : complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a hW r ξ t₁ = 0 :=
    complexFibrePrincipalCartierPoint_equation_zero C σ hSmooth q W i a hW r ξ t₁ h₁
  have hWeight := complexFibrePrincipalGreenNormCoefficient_change
    C σ hSmooth q W i a hW r R ξ hξ t₁ t₂ u hu hz z
  have hEval := complexFibrePrincipalCartierPoint_evaluation
    C σ hSmooth q W i a hW r z u
  have hWeight' :
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        q W i a hW r t₂ z =
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        q W i a hW r t₁ z /
        ‖cartierPointEquationEvaluation U y hp u‖ := by
    rw [hEval]
    simpa only [complexFibreCartierGreenNormCoefficient, R, ← hpole] using hWeight
  have key := cartierGeometricPointDualNorm_change
    x.ker U t₁ t₂ ht₁ ht₂ h₁ h₂ y hp
    u hu
    (complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
      q W i a hW r t₁ z)
    (complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
      q W i a hW r t₂ z)
    hPos hWeight' v
  exact key

end ArithCoh.Archimedean
