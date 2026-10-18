import RequestProject.Archimedean.ComplexFibreOriginalGreenDualMetric
import RequestProject.Archimedean.ComplexFibreOriginalGreenPoleCoefficientUniqueness
import Mathlib.Tactic.FieldSimp

/-!
# Faltings normalized Green function: original Cartier diagonal regularization

The actual original global multiplicative Green function, expressed on the
original complex curve's principal Cartier coordinate chart at p, has
already been factored as
  G(p,z) = |t(z)| H_p(z)
near the pole. Here t is the real ORIGINAL point Cartier equation,
not a formal local parameter supplied as a new hypothesis, and H_p is
the independently constructed normalized smooth positive Green
regular-part coefficient.

The diagonal two-jet/determinant comparison requires the EXACT
REGULARIZED quotient, rather than only the vanishing of G(p,p).
We now record that on the genuine locus where the original local
equation evaluation is nonzero,
  G(p,z)/|t(z)| = H_p(z).
The same H_p is C-infinity and positive on an actual open neighborhood
of the pole; its value at p is strictly positive and is the limit
of the regularized coefficient along the punctured chart.

The ratio is not arbitrarily assigned at the pole: its only extension
is the original global-Green regular-part H_p, and the independent
pole uniqueness result constrains any other continuous extension.

NOTE THE PRECISE SCOPE: this theorem establishes a smooth extension
of the quotient on the ORIGINAL nonvanishing equation locus.
It does not prove that the equation has no other zeros throughout a
chosen punctured neighborhood, nor the cotangent/jet isometry,
global smooth Hermitian atlas, canonical Bergman normalization,
Quillen determinant comparison, or theta descent.

Source U; no Lean/Lake/CI/kernel run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The original normalized Green function's actual local
Cartier-equation quotient has a POSITIVE SMOOTH extension
through its true diagonal p, given by the existing global
regular-part coefficient H_p.

The quotient equality is established on the precise
nonvanishing locus of the ORIGINAL Cartier equation
t(z), without assuming a made-up uniformizer or
nonvanishing on a larger, unproved region. -/
theorem complexFibreOriginalGreen_diagonal_regularized_ratio
    (p : ComplexRationalPoint C σ) :
    let d := complexFibreOriginalPoleDatum C σ hSmooth p
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    let E := complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i d.a rfl d.r
    let G := complexFibreCartierGreenInPrincipalChart
      C σ hSmooth P A hConnected p W i d.a rfl d.r
    let H := complexFibreOriginalGreenPointCoefficient
      C σ hSmooth P A hConnected p
    ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧
      ContDiffOn ℝ ∞ H S ∧
      (∀ z ∈ S, 0 < H z) ∧
      (∀ z ∈ S, E z d.equation ≠ 0 →
        G z / ‖E z d.equation‖ = H z) ∧
      Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 (H 0)) := by
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i d.a rfl d.r
  let G := complexFibreCartierGreenInPrincipalChart
    C σ hSmooth P A hConnected p W i d.a rfl d.r
  let H := complexFibreOriginalGreenPointCoefficient
    C σ hSmooth P A hConnected p
  obtain ⟨S,hOpen,hZero,hSmoothH,hPositive,hGreen⟩ :=
    complexFibreOriginalGreenCanonicalSection_smooth_near_pole
      C σ hSmooth P A hConnected p
  refine ⟨S,hOpen,hZero,hSmoothH,hPositive,?_,?_⟩
  · intro z hz hnz
    have hFactor := hGreen z hz
    change ‖E z d.equation‖ * H z = G z at hFactor
    have hNorm : ‖E z d.equation‖ ≠ (0 : ℝ) :=
      norm_ne_zero_iff.mpr hnz
    rw [← hFactor]
    field_simp [hNorm]
  · have hCont : ContinuousAt H (0 : ℂ) :=
      hSmoothH.continuousOn.continuousAt (hOpen.mem_nhds hZero)
    exact hCont.tendsto.mono_left nhdsWithin_le_nhds

end ArithCoh.Archimedean
