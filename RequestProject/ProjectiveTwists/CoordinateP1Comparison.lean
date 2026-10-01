module

public import RequestProject.ProjectiveTwists.CoordinateRatios
public import RequestProject.ProjectiveTwists.FiniteChartComparison
public import RequestProject.Geometry.P1Twist

/-! The actual N=1 sheaf comparison preserves the
established P1 frames, hence its chart maps and geometric restrictions. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.P1Geom HomogeneousLocalization

namespace ArithCoh.Projective
variable (R : Type) [CommRing R]

/-- The general projective-space ratio agrees with the existing projective-line ratio. -/
lemma coordinateRatioUnit_p1 : coordinateRatioUnit R 1 0 1 = P1Geom.xUnit R := by
  apply Units.ext
  apply (P1Geom.secEquiv₀₁ R).injective
  rw [P1Geom.secEquiv₀₁_xUnit]
  change P1Geom.secEquiv₀₁ R (resO inf_le_left (coordinateSection R 1 0 1)) =
    LaurentPolynomial.T 1
  refine (P1Geom.secEquiv₀₁_res₀ (R := R) (coordinateSection R 1 0 1)).trans ?_
  change Polynomial.toLaurent (P1Geom.secEquiv₀ R
    ((P1Geom.secAway (P1Geom.Xc 0) (P1Geom.Xc_mem 0) one_pos).symm
      (P1Geom.chartVar 0 1))) = LaurentPolynomial.T 1
  simp only [P1Geom.secEquiv₀, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    P1Geom.chartEquiv_chartVar, Polynomial.toLaurent_X]

lemma coordinatePowerCocycle_p1 (n : ℤ) :
    (coordinatePowerCocycle R 1 n).transition 0 1 =
      (P1Geom.twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) := by
  change (↑(coordinateRatioUnit R 1 0 1 ^ n) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = _
  rw [coordinateRatioUnit_p1]
  rfl

/-- The canonical actual sheaf isomorphism to the established `P1Twist`,
implemented by the two coordinate projections on every open. -/
def coordinateGluingP1Iso (n : ℤ) :
    chartModule (standardOpen R 1) (coordinatePowerCocycle R 1 n) ≅ P1Geom.P1Twist R n :=
  chartToTwoIso (coordinatePowerCocycle R 1 n) (P1Geom.twistUnit R n)
    (coordinatePowerCocycle_p1 R n)

/-- Explicit app formula, allowing all P1 chart compatibility to be checked. -/
lemma coordinateGluingP1Iso_hom_app (n : ℤ) (W : (P1Proj R).Opens)
    (s : ChartSec (standardOpen R 1) (coordinatePowerCocycle R 1 n) W) :
    (coordinateGluingP1Iso R n).hom.app W s =
      chartToTwoEquiv (coordinatePowerCocycle R 1 n) (P1Geom.twistUnit R n)
        (coordinatePowerCocycle_p1 R n) W s := rfl

/-- Exact preservation of the standard `X₀^n` frame on any subopen. -/
lemma coordinateGluingP1Iso_frame_zero (n : ℤ) {W : (P1Proj R).Opens}
    (hW : W ≤ U₀ R)
    (s : ChartSec (standardOpen R 1) (coordinatePowerCocycle R 1 n) W) :
    twoChartSecLeft (P1Geom.twistUnit R n) hW ((coordinateGluingP1Iso R n).hom.app W s) =
      chartSections (coordinatePowerCocycle R 1 n) 0 hW s := rfl

/-- Exact preservation of the standard `X₁^n` frame on any subopen. -/
lemma coordinateGluingP1Iso_frame_one (n : ℤ) {W : (P1Proj R).Opens}
    (hW : W ≤ U₁ R)
    (s : ChartSec (standardOpen R 1) (coordinatePowerCocycle R 1 n) W) :
    twoChartSecRight (P1Geom.twistUnit R n) hW ((coordinateGluingP1Iso R n).hom.app W s) =
      chartSections (coordinatePowerCocycle R 1 n) 1 hW s := rfl

/-- Compatibility with the actual geometric restriction maps. -/
lemma coordinateGluingP1Iso_res (n : ℤ) {W W' : (P1Proj R).Opens} (h : W' ≤ W)
    (s : ChartSec (standardOpen R 1) (coordinatePowerCocycle R 1 n) W) :
    (coordinateGluingP1Iso R n).hom.app W' (chartRes h s) =
      twoChartRes h ((coordinateGluingP1Iso R n).hom.app W s) := by
  exact TwoChartSec.ext' rfl rfl

end ArithCoh.Projective
