import RequestProject.RelativeCanonical.SectionCartierDualGreenOffPoleNorm

/-!
# Reciprocal Green metric on the original ideal fibre away from the pole

The original ideal inclusion gives the coordinate on O(-p)|_q.  Weighting
this coordinate by a positive Green value gives an actual Hermitian core
on that original fibre.  Its duality with the existing Green core on the
original dual-ideal fibre is proved for every pair of vectors using the
original point-dual comparison.  No metric compatibility is an input.

Source-only candidate; no Lean/Lake/kernel certification is claimed here.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of ℂ))
  [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _)
  (hne : q ≠ p)

/-- The Hermitian core on the actual original ideal fibre, using its
original inclusion as coordinate and the positive Green value as weight. -/
def sectionCartierOffPoleGreenIdealCore
    (g : ℝ) (hg : 0 < g) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre p.ker.toModules q) :=
  geometricFibreWeightedHermitianCore p.ker.toModules q
    (sectionCartierOffPoleInclusionEquiv f p q hp hq hne) g hg

/-- Every original ideal vector has norm equal to the modulus of its
actual inclusion coordinate divided by the Green value. -/
theorem sectionCartierOffPoleGreenIdealCore_norm
    (g : ℝ) (hg : 0 < g)
    (a : GeometricComplexPointFibre p.ker.toModules q) :
    letI := sectionCartierOffPoleGreenIdealCore f p q hp hq hne g hg
    letI : NormedAddCommGroup (GeometricComplexPointFibre p.ker.toModules q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖a‖ = ‖sectionCartierOffPoleInclusionEquiv f p q hp hq hne a‖ / g := by
  exact geometricFibreWeightedHermitianCore_norm p.ker.toModules q
    (sectionCartierOffPoleInclusionEquiv f p q hp hq hne) g hg a

/-- The genuine point-dual evaluation is multiplication of the two
intrinsic off-pole coordinates.  This is derived by expanding the ideal
vector in the inverse image of one under the original inclusion. -/
theorem sectionCartierOffPole_dual_evaluation_coordinates
    (s : GeometricComplexPointFibre (dual p.ker.toModules) q)
    (a : GeometricComplexPointFibre p.ker.toModules q) :
    sectionCartierPointDualComparison f p hp q s a =
      sectionCartierDualOffPoleCoordinate f p q hp hq hne s *
        sectionCartierOffPoleInclusionEquiv f p q hp hq hne a := by
  let c := sectionCartierOffPoleInclusionEquiv f p q hp hq hne
  have ha : a = c a • c.symm 1 := by
    apply c.injective
    rw [c.map_smul, c.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    sectionCartierPointDualComparison f p hp q s a =
        sectionCartierPointDualComparison f p hp q s (c a • c.symm 1) :=
      congrArg (sectionCartierPointDualComparison f p hp q s) ha
    _ = c a * sectionCartierPointDualComparison f p hp q s (c.symm 1) := by
      rw [(sectionCartierPointDualComparison f p hp q s).map_smul, smul_eq_mul]
    _ = sectionCartierDualOffPoleCoordinate f p q hp hq hne s *
        sectionCartierOffPoleInclusionEquiv f p q hp hq hne a := by
      rw [← sectionCartierDualOffPoleCoordinate_apply f p q hp hq hne]
      exact mul_comm _ _

/-- For every pair of actual ideal and dual-ideal fibre vectors, the norm
of the original evaluation equals the product of the two Green norms.
The reciprocal weight is thus certified by genuine dual evaluation. -/
theorem sectionCartierOffPoleGreenIdealCore_dual_evaluation_norm
    (g : ℝ) (hg : 0 < g)
    (s : GeometricComplexPointFibre (dual p.ker.toModules) q)
    (a : GeometricComplexPointFibre p.ker.toModules q) :
    letI := sectionCartierOffPoleGreenIdealCore f p q hp hq hne g hg
    letI : NormedAddCommGroup (GeometricComplexPointFibre p.ker.toModules q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI := sectionCartierOffPoleGreenDualCore f p q hp hq hne g hg
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual p.ker.toModules) q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖sectionCartierPointDualComparison f p hp q s a‖ = ‖a‖ * ‖s‖ := by
  rw [sectionCartierOffPoleGreenIdealCore_norm f p q hp hq hne g hg a,
    sectionCartierOffPoleGreenDualCore_norm f p q hp hq hne g hg s,
    sectionCartierOffPole_dual_evaluation_coordinates f p q hp hq hne s a,
    norm_mul]
  field_simp [ne_of_gt hg] <;> ring

/-- The original canonical dual section evaluates as the original ideal
inclusion, so its prescribed Green length fixes the reciprocal ideal norm. -/
theorem sectionCartierOffPoleGreenIdealCore_canonical_evaluation_norm
    (g : ℝ) (hg : 0 < g)
    (a : GeometricComplexPointFibre p.ker.toModules q) :
    letI := sectionCartierOffPoleGreenIdealCore f p q hp hq hne g hg
    letI : NormedAddCommGroup (GeometricComplexPointFibre p.ker.toModules q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierGeometricPointInclusion p.ker q a‖ = ‖a‖ * g := by
  letI := sectionCartierOffPoleGreenDualCore f p q hp hq hne g hg
  letI : NormedAddCommGroup
      (GeometricComplexPointFibre (dual p.ker.toModules) q) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  have h := sectionCartierOffPoleGreenIdealCore_dual_evaluation_norm
    f p q hp hq hne g hg (cartierCanonicalDualPoint p.ker q) a
  rw [sectionCartierPointDualComparison_canonical,
    sectionCartierOffPoleGreenDualCore_canonical_norm f p q hp hq hne g hg] at h
  exact h

/-- The unique ideal vector whose actual inclusion is one has reciprocal
Green length.  No arbitrary ideal frame or normalization is supplied. -/
theorem sectionCartierOffPoleGreenIdealCore_unit_norm
    (g : ℝ) (hg : 0 < g) :
    letI := sectionCartierOffPoleGreenIdealCore f p q hp hq hne g hg
    letI : NormedAddCommGroup (GeometricComplexPointFibre p.ker.toModules q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖(sectionCartierOffPoleInclusionEquiv f p q hp hq hne).symm 1‖ = g⁻¹ := by
  rw [sectionCartierOffPoleGreenIdealCore_norm f p q hp hq hne g hg,
    LinearEquiv.apply_symm_apply, norm_one, one_div]

end ArithCoh.RelativeCanonical
