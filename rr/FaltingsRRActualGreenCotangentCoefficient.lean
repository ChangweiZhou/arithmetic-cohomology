import FaltingsRRActualCartierCotangentCoordinate
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight

/-! Exact original Green metric input for the SAME cotangent differential
coordinate used in the accepted global omegaAdj map. The regular part is
original, not a free rho; the differential is the SAME Cartier section.
Immediate consumer: canonical tensor metric → native residue Gram/degree. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance cotangentGreenTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (c : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth c)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (hc : W ≤ cotangentFrameDom C σ hSmooth c)
local instance cotangentGreenAlgebra : Algebra ℂ Γ(complexFibre C σ,W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Original Green pole coefficient is exactly the inverse norm of the
actual cotangent coordinate of the SAME original Cartier section, times
the original regular-part exponential. No coordinate/metric equality is
supplied as a hypothesis. -/
theorem actualOriginalGreenCoefficient_cotangent
    (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth c W i a hW r).target)
    (b : Γ(complexFibre C σ,W)) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W i a hW r b 0 =
      Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected c).val c).re) /
        ‖complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r 0
          ((cotangentFrame C σ hSmooth c).e W hc
            (coordinateDifferentialSectionsEquiv C σ W
              (by rw [hW]; exact (complexFibreChosenChart C σ hSmooth c).isAffineOpen.basicOpen a)
              (KaehlerDifferential.D ℂ _ b)))‖ := by
  have h := complexFibreCartierGreenNormCoefficient_pole C σ hSmooth P A hConnected c W i a hW r b
  rw [complexFibreCartierGreen_chartPole_eq_zero] at h
  rw [h]
  rw [actualPrincipalCotangentCoordinate_D C σ hSmooth c W i a hW r hc 0 hzero b]
end ArithCoh.Faltings.RiemannRochConstruction
