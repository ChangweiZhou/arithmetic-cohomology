import RequestProject.Archimedean.ComplexFibreGreenReciprocity
import RequestProject.Faltings.Calculus.DeterminantFrameReverse

/-!
# Faltings 1984, Theorem 1(iii): original Green and residue-framed insertion

Previous isolated Faltings modules handled finite, possibly repeated
divisor occurrences using an arbitrary symmetric Green factor and
an arbitrary diagonal scalar rho. An older M5 specialization still
depends on separately supplied spectral M5ArakelovGreenData.

This file specializes the EXISTING insertion metric calculation to
the actual constructed normalized Green function on the ORIGINAL
complex fibre of the arithmetic curve.

Producers (not invented inputs):
  * Green reciprocity: `complexFibreMultiplicativeGreen_reciprocity`;
  * strictly positive off-pole Green:
    `complexFibreMultiplicativeGreen_pos`;
  * canonical local logarithmic residue coefficient:
    `complexFibreLogRegularPart`, with the genuine ratio limit
    `complexFibreMultiplicativeGreen_ratio_limit`.

The diagonal scalar is thus DEFINED from the original analytic
regular-part function at the actual point, in its original chosen
canonical point chart, not independently supplied.

IMPORTANT: the area witness A is a source-level positive smooth area.
The independent identification with Faltings's CANONICAL genus-g
orthonormal-holomorphic-differential measure remains open. Likewise
the chosen local coordinate coefficient must be identified with the
intrinsic residue/tangent fibre line norm before Theorem 1(iii).

Conclusions:
  (1) original indexed kernel symmetric and positive off diagonal;
  (2) exact repeated-point recurrence with that original rho;
  (3) actual original-Green numeric/framed determinant insertion
      isometry, for any chosen nonzero determinant frames.

REMAINING IMPORTANT OBSTRUCTION: the frames and their transition
are STILL NOT proved to be the complexification of the genuine
`DRR.Divisor.arithmeticInsertion` on its independent original
determinant-cohomology line, nor descended via theta/Abel-Jacobi.
Therefore this source does NOT claim full Faltings Theorem 1(iii).
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped BigOperators Topology

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance originalGreenFramePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (FP : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

variable {I : Type*} [Fintype I] [DecidableEq I]
  (points : I ↪ ComplexRationalPoint C σ)

/-- Faltings's ORIGINAL, already constructed multiplicative Green
function, restricted to an injectively indexed finite set of actual
complex rational points. No M5 spectral Green premise occurs. -/
noncomputable def originalIndexedGreenFactor (i j : I) : ℝ :=
  complexFibreMultiplicativeGreen C σ hSmooth FP A hConnected
    (points i) (points j)

/-- Reciprocity of the ORIGINAL Green kernel, proved upstream from
the weak Green PDE, disjoint cutoffs and normalized means. -/
theorem originalIndexedGreenFactor_symm (i j : I) :
    originalIndexedGreenFactor C σ hSmooth FP A hConnected points i j =
      originalIndexedGreenFactor C σ hSmooth FP A hConnected points j i := by
  exact complexFibreMultiplicativeGreen_reciprocity
    C σ hSmooth FP A hConnected (points i) (points j)

theorem originalIndexedGreenFactor_pos
    (i j : I) (hij : i ≠ j) :
    0 < originalIndexedGreenFactor C σ hSmooth FP A hConnected points i j := by
  have hpq : points j ≠ points i := by
    intro h
    exact hij (points.injective h).symm
  exact complexFibreMultiplicativeGreen_pos
    C σ hSmooth FP A hConnected (points i) (points j) hpq

/-- Actual p.393 normalized Green diagonal regular part in each
originally chosen canonical local coordinate around the indexed point.
It is NOT an absolute real number independent of changing that chart;
the residue-frame covariance is supplied separately by
`M5ActualChartDiagonalGreen` / `DiagonalFrameCovariance`. -/
noncomputable def originalGreenResidueLog (i : I) : ℝ :=
  -((complexFibreLogRegularPart C σ hSmooth FP A hConnected
    (points i)).val (points i)).re

/-- The log residue scalar has the genuine geometric positive ratio
limit, not a free input. The point-chart and pole are the actual
canonical point-chart construction already used by Green. -/
theorem originalGreenResidue_ratio_limit (i : I) :
    Filter.Tendsto
      (fun z : ℂ =>
        complexFibreMultiplicativeGreen C σ hSmooth FP A hConnected
          (points i)
          ((complexFibreLineFrameChart C σ hSmooth
              (SheafOfModules.unit C.X.ringCatSheaf)
              (complexFibreCanonicalUnitFrameChart C σ (points i))).symm z) /
          ‖z - complexFibreCutoffLogChartPole C σ hSmooth (points i)‖)
      (𝓝[≠] (complexFibreCutoffLogChartPole C σ hSmooth (points i)))
      (𝓝 (Real.exp (originalGreenResidueLog
        C σ hSmooth FP A hConnected points i))) := by
  simpa only [originalGreenResidueLog] using
    (complexFibreMultiplicativeGreen_ratio_limit
      C σ hSmooth FP A hConnected (points i))

/-- The actual Green-and-residue log potential of the finite divisor
in its chosen original point charts (including arbitrary repetitions). -/
noncomputable def originalGreenDivisorNormScale (D : I → ℝ) : ℝ :=
  repeatedPointGreenNormScale
    (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
    (originalGreenResidueLog C σ hSmooth FP A hConnected points) D

theorem originalGreenDivisorNormScale_pos (D : I → ℝ) :
    0 < originalGreenDivisorNormScale
      C σ hSmooth FP A hConnected points D :=
  repeatedPointGreenNormScale_pos _ _ D

/-- The exact source-normalized insertion factor for the original
Green potential, with diagonal repetitions handled by the residue
regular part, not by log G(p,p). -/
theorem originalGreenDivisorNormScale_insert
    (D : I → ℝ) (i : I) :
    originalGreenDivisorNormScale
      C σ hSmooth FP A hConnected points (insertPointWeight D i) =
      originalGreenDivisorNormScale
        C σ hSmooth FP A hConnected points D *
        Real.exp (greenInsertionFibreLog
          (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
          (originalGreenResidueLog C σ hSmooth FP A hConnected points)
          D i) := by
  exact repeatedPointGreenNormScale_insert
    (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
    (originalGreenResidueLog C σ hSmooth FP A hConnected points)
    (originalIndexedGreenFactor_symm C σ hSmooth FP A hConnected points)
    D i

/-- In source-normalized chosen determinant FRAMES, the original
Green kernel gives the exact Faltings insertion norm equality.
This is a genuine specialization of previously proved algebra,
but NOT YET the independently constructed DRR insertion map. -/
theorem originalGreen_fr_detInsertion_isometry
    (frame : (I → ℝ) → ℂ) (hframe : ∀ D, frame D ≠ 0)
    (D : I → ℝ) (i : I) (z : ℂ) :
    greenDeterminantFrameNorm
        (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
        (originalGreenResidueLog C σ hSmooth FP A hConnected points)
        frame (insertPointWeight D i)
        (greenDeterminantFrameInsertion frame D i z) =
      greenDeterminantFrameNorm
        (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
        (originalGreenResidueLog C σ hSmooth FP A hConnected points)
        frame D z *
        Real.exp (greenInsertionFibreLog
          (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
          (originalGreenResidueLog C σ hSmooth FP A hConnected points)
          D i) := by
  exact greenDeterminantFrameInsertion_isometry
    (originalIndexedGreenFactor C σ hSmooth FP A hConnected points)
    (originalGreenResidueLog C σ hSmooth FP A hConnected points)
    (originalIndexedGreenFactor_symm C σ hSmooth FP A hConnected points)
    frame hframe D i z

end ArithCoh.Faltings.Calculus
