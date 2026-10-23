module
public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.ProjectiveTwists.CoordinateP1Comparison
/-! Actual N=1 sheaf isomorphism, preserving the existing
coordinate frames and their actual restriction maps. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Geom ArithCoh.P1Geom
namespace ArithCoh.Projective
variable (R : Type) [CommRing R]

/-- The newly constructed `O(n)` on Proj in two variables is canonically the established P1Twist. -/
def PNTwist_p1_iso (n : ℤ) : PNTwist R 1 n ≅ P1Geom.P1Twist R n :=
  coordinateGluingP1Iso R n

lemma PNTwist_p1_iso_frame_zero (n : ℤ) {W : (P1Proj R).Opens} (hW : W ≤ U₀ R)
    (s : Γ(PNTwist R 1 n, W)) :
    twoChartSecLeft (P1Geom.twistUnit R n) hW ((PNTwist_p1_iso R n).hom.app W s) =
      twistChartSections R 1 n 0 hW s := rfl

lemma PNTwist_p1_iso_frame_one (n : ℤ) {W : (P1Proj R).Opens} (hW : W ≤ U₁ R)
    (s : Γ(PNTwist R 1 n, W)) :
    twoChartSecRight (P1Geom.twistUnit R n) hW ((PNTwist_p1_iso R n).hom.app W s) =
      twistChartSections R 1 n 1 hW s := rfl

/-- The polynomial coordinate on chart zero is preserved, not merely an abstract sheaf iso. -/
lemma PNTwist_p1_iso_chart_zero (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R)) :
    secEquiv₀ R (twoChartSecLeft (P1Geom.twistUnit R n) le_rfl
      ((PNTwist_p1_iso R n).hom.app (U₀ R) s)) =
    secEquiv₀ R (twistChartSections R 1 n 0 le_rfl s) := rfl

/-- The polynomial coordinate on chart one is preserved. -/
lemma PNTwist_p1_iso_chart_one (n : ℤ) (s : Γ(PNTwist R 1 n, U₁ R)) :
    secEquiv₁ R (twoChartSecRight (P1Geom.twistUnit R n) le_rfl
      ((PNTwist_p1_iso R n).hom.app (U₁ R) s)) =
    secEquiv₁ R (twistChartSections R 1 n 1 le_rfl s) := rfl

/-- The Laurent coordinate on the overlap is preserved. -/
lemma PNTwist_p1_iso_overlap (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R ⊓ U₁ R)) :
    secEquiv₀₁ R (twoChartSecLeft (P1Geom.twistUnit R n) inf_le_left
      ((PNTwist_p1_iso R n).hom.app (U₀ R ⊓ U₁ R) s)) =
    secEquiv₀₁ R (twistChartSections R 1 n 0 inf_le_left s) := rfl

/-- Commutation with actual restriction maps as sheaf morphisms. -/
lemma PNTwist_p1_iso_res (n : ℤ) {W W' : (P1Proj R).Opens} (h : W' ≤ W)
    (s : Γ(PNTwist R 1 n, W)) :
    (PNTwist_p1_iso R n).hom.app W'
      ((PNTwist R 1 n).presheaf.map (homOfLE h).op s) =
    (P1Geom.P1Twist R n).presheaf.map (homOfLE h).op
      ((PNTwist_p1_iso R n).hom.app W s) := by
  exact TwoChartSec.ext' rfl rfl

end ArithCoh.Projective
