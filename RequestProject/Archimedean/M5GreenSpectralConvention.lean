module
public import RequestProject.Archimedean.M5GreenConvention
public import RequestProject.Archimedean.M5GreenConstruction
/-! Spectral convention regression: the Faltings log adapter acts by the
negative of the M5 inverse eigenvalue. This is an identity on the supplied
spectral data, not a comparison with a geometric scalar Laplacian. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

theorem m5FaltingsGreenLog_spectral_inversion
    (D : ArakelovGreenSpectralData C σ hSmooth)
    (metric : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (m : ℕ) (P : ComplexRationalPoint C σ) :
    (∫ Q, m5FaltingsGreenLog C σ hSmooth L (D.toM5ArakelovGreenData L metric) P Q *
      D.eigfun m Q ∂D.vol) = -(D.eigval m * D.eigfun m P) := by
  change (∫ Q, -m5GreenExtend C σ D.green P Q * D.eigfun m Q ∂D.vol) = _
  simp_rw [neg_mul]
  rw [integral_neg,D.green_inversion]
end ArithCoh.Archimedean
