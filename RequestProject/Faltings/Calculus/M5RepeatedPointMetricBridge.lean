import RequestProject.Faltings.Calculus.RepeatedPointGreenMetric
import RequestProject.Faltings.Calculus.M5GreenFiniteMetricBridge

/-!
# Faltings (1984) Theorem 1(iii): nonreduced Green insertions at M5 complex points

This specializes the verified repeated-point quadratic insertion potential
to the EXISTING M5 Arakelov Green data on actual complex rational points.
The finite index type enumerates DISTINCT geometric points; the real
coefficient vector records arbitrarily many occurrences at each point.

Unlike a free abstract Green kernel, off-diagonal positivity, symmetry,
and the printed sign convention g = -log G all follow from M5 proofs.
The diagonal residue/tangent log norm rho is explicitly separate input;
the M5 analytic metric is *not* proved to induce rho.

M5ArakelovGreenData itself depends on spectral analytic data whose
existence is not yet unconditional. These are numerical factors on an
indexed divisor, not metrics on the actual determinant-cohomology lines,
and this is not Faltings Theorem 1 or arithmetic RR.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An injective finite labelling of geometric complex points
evaluates the PRE-EXISTING M5 Green kernel, not a second Green source. -/
def m5IndexedGreenFactor
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (i j : I) : ℝ :=
  m5OffDiagonalGreenFactor C sigma hSmooth L G (points i) (points j)

theorem m5IndexedGreenFactor_symm
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma) (i j : I) :
    m5IndexedGreenFactor C sigma hSmooth L G points i j =
      m5IndexedGreenFactor C sigma hSmooth L G points j i := by
  exact m5OffDiagonalGreenFactor_symm C sigma hSmooth L G (points i) (points j)

theorem m5IndexedGreenFactor_pos
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (i j : I) (hij : i ≠ j) :
    0 < m5IndexedGreenFactor C sigma hSmooth L G points i j := by
  have hpts : points i ≠ points j := by
    intro heq
    exact hij (points.injective heq)
  exact m5OffDiagonalGreenFactor_pos C sigma hSmooth L G (points i) (points j) hpts

/-- Off diagonal, log G equals minus the actual M5 Green function,
with no diagonal log-evaluation. -/
theorem m5IndexedGreenFactor_log
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (i j : I) (hij : i ≠ j) :
    Real.log (m5IndexedGreenFactor C sigma hSmooth L G points i j) =
      -G.green ⟨(points i, points j),
        (fun heq => hij (points.injective heq))⟩ := by
  exact m5OffDiagonalGreenFactor_log C sigma hSmooth L G
    (points i) (points j) (fun heq => hij (points.injective heq))

/-- The exact nonreduced log potential over ACTUAL M5 complex points.
Only rho (tangent-fibre logarithmic norm in selected frames) remains input. -/
def m5RepeatedPointLogMetric
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (rho : I → ℝ) (D : I → ℝ) : ℝ :=
  repeatedPointGreenLogMetric
    (m5IndexedGreenFactor C sigma hSmooth L G points) rho D

theorem m5RepeatedPointLogMetric_insert
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (rho : I → ℝ) (D : I → ℝ) (p : I) :
    m5RepeatedPointLogMetric C sigma hSmooth L G points rho
        (insertPointWeight D p) =
      m5RepeatedPointLogMetric C sigma hSmooth L G points rho D +
        greenInsertionFibreLog
          (m5IndexedGreenFactor C sigma hSmooth L G points) rho D p := by
  exact repeatedPointGreenLogMetric_insert
    (m5IndexedGreenFactor C sigma hSmooth L G points) rho
    (m5IndexedGreenFactor_symm C sigma hSmooth L G points) D p

/-- Two copies of one geometric point: the diagonal fibre norm enters
three times, not via a fictitious value log G(P,P). -/
theorem m5RepeatedPointLogMetric_double
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (rho : I → ℝ) (p : I) :
    m5RepeatedPointLogMetric C sigma hSmooth L G points rho
      (insertPointWeight (pointMass p) p) = 3 * rho p := by
  exact repeatedPointGreenLogMetric_double
    (m5IndexedGreenFactor C sigma hSmooth L G points) rho
    (m5IndexedGreenFactor_symm C sigma hSmooth L G points) p

/-- Strictly positive Green insertion scale from the original M5 source. -/
def m5RepeatedPointNormScale
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (rho : I → ℝ) (D : I → ℝ) : ℝ :=
  repeatedPointGreenNormScale
    (m5IndexedGreenFactor C sigma hSmooth L G points) rho D

theorem m5RepeatedPointNormScale_pos
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (rho : I → ℝ) (D : I → ℝ) :
    0 < m5RepeatedPointNormScale C sigma hSmooth L G points rho D :=
  repeatedPointGreenNormScale_pos _ _ _

theorem m5RepeatedPointNormScale_insert
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (points : I ↪ ComplexRationalPoint C sigma)
    (rho : I → ℝ) (D : I → ℝ) (p : I) :
    m5RepeatedPointNormScale C sigma hSmooth L G points rho
        (insertPointWeight D p) =
      m5RepeatedPointNormScale C sigma hSmooth L G points rho D *
        Real.exp (greenInsertionFibreLog
          (m5IndexedGreenFactor C sigma hSmooth L G points) rho D p) := by
  exact repeatedPointGreenNormScale_insert
    (m5IndexedGreenFactor C sigma hSmooth L G points) rho
    (m5IndexedGreenFactor_symm C sigma hSmooth L G points) D p

end ArithCoh.Faltings.Calculus
