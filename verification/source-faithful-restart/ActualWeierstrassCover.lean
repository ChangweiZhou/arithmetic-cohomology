import QuadraticCoverCharts
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
The cover in `UnramifiedQuadraticCover` on the actual Mathlib affine coordinate
ring of a Weierstrass curve, with a selected nonzero two-torsion point placed
at (0,0): a₁ = a₃ = a₆ = 0. No replacement of the curve by an abstract set
or a scalar comparison is made here.

The equations give x = s², y = st, t² = s⁴ + a₂s² + a₄. The chart t ≠ 0
contains the full fibre over (0,0), which the x-invertible Kummer chart omits.
Identification with the Tate uniformization and the infinite theta-root
coverings requires further work; this file does not assert Corollary 3.12.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Polynomial
open scoped Polynomial.Bivariate

namespace Iut.SourceFaithful.ActualWeierstrassCover

universe u
variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K)

abbrev Base := W.CoordinateRing

def x : Base W := algebraMap K[X] (Base W) X
def y : Base W := AdjoinRoot.root W.polynomial
def cofactor : Base W := x W ^ 2 + algebraMap K (Base W) W.a₂ * x W +
  algebraMap K (Base W) W.a₄

lemma coordinate_equation : y W ^ 2 + algebraMap K (Base W) W.a₁ * x W * y W +
    algebraMap K (Base W) W.a₃ * y W = x W ^ 3 +
    algebraMap K (Base W) W.a₂ * x W ^ 2 + algebraMap K (Base W) W.a₄ * x W +
    algebraMap K (Base W) W.a₆ := by
  have h := AdjoinRoot.mk_self (f := W.polynomial)
  simp only [WeierstrassCurve.Affine.polynomial, map_add, map_mul, map_pow] at h
  change y W ^ 2 + (algebraMap K (Base W) W.a₁ * x W +
    algebraMap K (Base W) W.a₃) * y W - (x W ^ 3 +
    algebraMap K (Base W) W.a₂ * x W ^ 2 + algebraMap K (Base W) W.a₄ * x W +
    algebraMap K (Base W) W.a₆) = 0 at h
  linear_combination h

lemma curve_relation (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (h6 : W.a₆ = 0) :
    y W ^ 2 = x W * cofactor W := by
  have h := coordinate_equation W
  simp only [h1, h3, h6, map_zero, zero_mul, add_zero] at h
  dsimp [cofactor]
  linear_combination h

lemma charts_cover (h4 : W.a₄ ≠ 0) : IsCoprime (x W) (cofactor W) := by
  let b := algebraMap K (Base W) W.a₄⁻¹
  have hb : b * algebraMap K (Base W) W.a₄ = 1 := by
    dsimp [b]
    rw [← map_mul, inv_mul_cancel₀ h4, map_one]
  refine ⟨-b * (x W + algebraMap K (Base W) W.a₂), b, ?_⟩
  dsimp [cofactor]
  linear_combination hb

abbrev Cover := UnramifiedQuadraticCover.Cover (x W) (cofactor W) (y W)

instance finite : Module.Finite (Base W) (Cover W) := inferInstance

/-- The cover is finite and étale over the actual coordinate ring of E minus O. -/
lemma etale (h2 : (2 : K) ≠ 0) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (h6 : W.a₆ = 0) (h4 : W.a₄ ≠ 0) : Algebra.Etale (Base W) (Cover W) := by
  apply UnramifiedQuadraticCover.etale
  · simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (algebraMap K (Base W))
  · exact curve_relation W h1 h3 h6
  · exact charts_cover W h4

def s : Cover W := UnramifiedQuadraticCover.s (x W) (cofactor W) (y W)
def t : Cover W := UnramifiedQuadraticCover.t (x W) (cofactor W) (y W)

lemma s_sq : s W ^ 2 = algebraMap (Base W) (Cover W) (x W) :=
  UnramifiedQuadraticCover.s_sq _ _ _

lemma s_mul_t : s W * t W = algebraMap (Base W) (Cover W) (y W) :=
  UnramifiedQuadraticCover.s_mul_t _ _ _

/-- An equation of the actual covering curve, not a relation postulated on a model. -/
lemma quartic_equation : t W ^ 2 = s W ^ 4 +
    algebraMap (Base W) (Cover W) (algebraMap K (Base W) W.a₂) * s W ^ 2 +
    algebraMap (Base W) (Cover W) (algebraMap K (Base W) W.a₄) := by
  have h := UnramifiedQuadraticCover.t_sq (x W) (cofactor W) (y W)
  change t W ^ 2 = algebraMap (Base W) (Cover W) (cofactor W) at h
  dsimp only [cofactor] at h
  rw [map_add, map_add, map_pow, map_mul, ← s_sq] at h
  convert h using 1; ring

def involution : Cover W ≃ₐ[Base W] Cover W :=
  UnramifiedQuadraticCover.involution _ _ _

lemma involution_s : involution W (s W) = -(s W) :=
  UnramifiedQuadraticCover.involution_s _ _ _

lemma involution_t : involution W (t W) = -(t W) :=
  UnramifiedQuadraticCover.involution_t _ _ _

lemma origin_nonsingular (h3 : W.a₃ = 0) (h6 : W.a₆ = 0) (h4 : W.a₄ ≠ 0) :
    W.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_zero, h3]
  exact ⟨h6, Or.inr h4⟩

/-- Evaluation at the previously excluded two-torsion point is a genuine
algebra homomorphism out of the curve's coordinate ring. -/
def origin (h6 : W.a₆ = 0) : Base W →ₐ[K] K :=
  AdjoinRoot.liftAlgHom W.polynomial (aeval (0 : K)) 0 (by
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add,
      eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp [h6])

@[simp] lemma origin_x (h6 : W.a₆ = 0) : origin W h6 (x W) = 0 := by
  simp [origin, x]

@[simp] lemma origin_y (h6 : W.a₆ = 0) : origin W h6 (y W) = 0 := by
  simp [origin, y]

@[simp] lemma origin_cofactor (h6 : W.a₆ = 0) : origin W h6 (cofactor W) = W.a₄ := by
  simp [cofactor]

lemma origin_in_second_chart (h6 : W.a₆ = 0) (h4 : W.a₄ ≠ 0) :
    IsUnit (origin W h6 (cofactor W)) := by
  simpa using isUnit_iff_ne_zero.mpr h4

end Iut.SourceFaithful.ActualWeierstrassCover
