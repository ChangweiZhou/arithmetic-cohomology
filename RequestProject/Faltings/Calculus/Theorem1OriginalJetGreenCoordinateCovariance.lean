import RequestProject.Faltings.Calculus.Theorem1OriginalGreenJetResidue
import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoCoordinateCovariance

/-!
# Faltings Green residue and the actual two-point quotient coordinate change

The original regularized Green coefficient H_t at the point p is
computed from the ACTUAL global normalized Green potential, with the
original Cartier equation t. Independently, the actual length-two
quotient of original affine sheaf sections has determinant coordinates
which change by the inverse original derivative of a regular parameter y.

This file combines those two PRODUCERS: for ANY original regular
affine section y with nonzero Kähler derivative at the pole,

  H_t(p) * |y'(p)| * |det_y J_p(1,t)|
    = exp(-Re originalLogRegularPart(p)).

Here det_y J_p(1,t)=t'(p)/y'(p) comes from the actual ORIGINAL jet
quotient, not an arbitrarily chosen residue-frame scalar.
The derivative factors cancel. Therefore the normalized Green
residue is independent of the ORIGINAL local coordinate y.

This is the genuine local analytic/geometric covariance needed
by the original two-point insertion map, with no theta, Quillen
or arithmetic determinant isometry premise.

Global sheaf descent of the length-two divisor, two-term
cohomological insertion comparison and RR are still open.
No Lean compilation was run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (FP : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : ComplexRationalPoint C σ)
  (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart
    C σ hSmooth p W i a hW r).target)

local instance originalJetGreenReparameterizationAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Full original local coordinate cancellation. All three inputs
are geometric: the original point-ideal generator t, the original
regular parameter section y, and the original global Green kernel. -/
theorem originalGreenFirstJetResidue_reparametrization
    (t y : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r 0).toRingHom =
        Ideal.span {t})
    (hy : complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r 0 hzero y ≠ 0) :
    complexFibreCartierGreenNormCoefficient
      C σ hSmooth FP A hConnected p W i a hW r t 0 *
      ‖complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r 0 hzero y‖ *
      ‖complexFibreOriginalLengthTwoReparametrizedDet
        C σ hSmooth p W i a hW r 0 hzero
        y (1 : ComplexFibreOpenSectionRing C σ W) t 0
        (by simpa only [complexFibreOriginalSectionDSlope,
            dslope_same] using hy)‖ =
      Real.exp
        (-((complexFibreLogRegularPart
          C σ hSmooth FP A hConnected p).val p).re) := by
  let D := complexFibrePrincipalChartDerivativeLinear
    C σ hSmooth p W i a hW r 0 hzero
  let H := complexFibreCartierGreenNormCoefficient
    C σ hSmooth FP A hConnected p W i a hW r t 0
  have hdy : ‖D y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hbasis := complexFibrePrincipalOriginalFirstJetDet_cartier_basis
    C σ hSmooth p W i a hW r 0 hzero t hker
  have hgreen := originalGreenCartierFirstJetResidue_exact
    C σ hSmooth FP A hConnected p W i a hW r hzero t hker
  rw [hbasis.1] at hgreen
  have hparam := complexFibreOriginalLengthTwoReparametrizedDet_at_diagonal
    C σ hSmooth p W i a hW r 0 hzero
    y (1 : ComplexFibreOpenSectionRing C σ W) t hy
  rw [hparam, hbasis.1, norm_div]
  change H * ‖D y‖ * (‖D t‖ / ‖D y‖) = _
  calc
    H * ‖D y‖ * (‖D t‖ / ‖D y‖) =
        H * ‖D t‖ := by
      field_simp [hdy]
      ring
    _ = _ := hgreen

/-- The exact original Green residue is independent of two actual
regular parameter sections y1 and y2 on the same genuine chart.
The equality is obtained by TWO applications of the original
geometric cancellation theorem, with no comparison assumption. -/
theorem originalGreenFirstJetResidue_coordinate_independent
    (t y1 y2 : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r 0).toRingHom =
        Ideal.span {t})
    (hy1 : complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r 0 hzero y1 ≠ 0)
    (hy2 : complexFibrePrincipalChartDerivativeLinear
      C σ hSmooth p W i a hW r 0 hzero y2 ≠ 0) :
    ‖complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r 0 hzero y1‖ *
      ‖complexFibreOriginalLengthTwoReparametrizedDet
        C σ hSmooth p W i a hW r 0 hzero
        y1 (1 : ComplexFibreOpenSectionRing C σ W) t 0
        (by simpa only [complexFibreOriginalSectionDSlope,
            dslope_same] using hy1)‖ =
    ‖complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r 0 hzero y2‖ *
      ‖complexFibreOriginalLengthTwoReparametrizedDet
        C σ hSmooth p W i a hW r 0 hzero
        y2 (1 : ComplexFibreOpenSectionRing C σ W) t 0
        (by simpa only [complexFibreOriginalSectionDSlope,
            dslope_same] using hy2)‖ := by
  let D := complexFibrePrincipalChartDerivativeLinear
    C σ hSmooth p W i a hW r 0 hzero
  have hn1 := complexFibreOriginalLengthTwoReparametrizedDet_at_diagonal
    C σ hSmooth p W i a hW r 0 hzero y1
    (1 : ComplexFibreOpenSectionRing C σ W) t hy1
  have hn2 := complexFibreOriginalLengthTwoReparametrizedDet_at_diagonal
    C σ hSmooth p W i a hW r 0 hzero y2
    (1 : ComplexFibreOpenSectionRing C σ W) t hy2
  have ht := (complexFibrePrincipalOriginalFirstJetDet_cartier_basis
    C σ hSmooth p W i a hW r 0 hzero t hker).1
  rw [hn1, hn2, ht, norm_div, norm_div]
  have h1 : ‖D y1‖ ≠ 0 := norm_ne_zero_iff.mpr hy1
  have h2 : ‖D y2‖ ≠ 0 := norm_ne_zero_iff.mpr hy2
  calc
    ‖D y1‖ * (‖D t‖ / ‖D y1‖) =
        ‖D t‖ := by
          field_simp [h1]
    _ = ‖D y2‖ * (‖D t‖ / ‖D y2‖) := by
          field_simp [h2]

end ArithCoh.Faltings.Calculus
