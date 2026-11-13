import RequestProject.Archimedean.M5GreenConvention
import RequestProject.Faltings.Calculus.ReducedGreenMetricProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RequestProject.Archimedean.M5ArakelovGreen

/-!
# Faltings (1984), Theorem 1(iii): finite point insertion from the
# existing complex-curve Arakelov Green kernel data (M5)

Do NOT produce another Green kernel. The existing
Archimedean/M5ArakelovGreen.lean defines the off-diagonal
green function on ACTUAL ComplexRationalPoint C σ and proves
its symmetry from named Arakelov Green data.
Archimedean/M5GreenConstruction.lean constructs that data
from a specified spectral system; **existence of that spectral
system remains a named analytic hypothesis**.

SIGN / SOURCE CROSSWALK (printed p. 393):
Faltings writes g_F(P,Q) = log G_F(P,Q) off the diagonal, and
states that -g_F is the inverse of the positive elliptic Laplacian.
The field `G.green` in the existing M5 spectral construction denotes
the *positive inverse* kernel, i.e. the sign corresponding to -g_F.
Thus exp(-G.green) is the correct multiplicative Green factor.
This does NOT prove the analytic identification of the spectral M5
kernel with the normalized geometric Green kernel.

Here we instantiate the previously PROVED finite reduced-divisor
Green product metric with this existing source. Symmetry,
strict positivity, pair normalization, and the finite insertion
recurrence follow by proof; they are not new assumptions.

This is NOT Faltings's determinant-of-cohomology line metric:
the M5 structure still carries a separately supplied line metric,
and no equality between that metric and G-derived point-fibre norms
is asserted. The geometric determinant insertion isometry and
the canonical theta/Jacobian descent remain open (Issue #24).
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules)

local instance : DecidableEq (ComplexRationalPoint C σ) := Classical.decEq _

/-- Positive pointwise Arakelov Green factor exp(-g(P,Q)) for
DISTINCT geometric complex points. The diagonal is set to 0,
reflecting that the original multiplicative Green function vanishes
there; no logarithm at the singular diagonal will be evaluated. -/
noncomputable def m5OffDiagonalGreenFactor
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) : ℝ := by
  classical
  exact if h : P ≠ Q then Real.exp (-G.green ⟨(P, Q), h⟩) else 0

/-- The Faltings adapter is exactly the shared M5 multiplicative convention,
including its zero diagonal. -/
theorem m5OffDiagonalGreenFactor_eq_shared
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) :
    m5OffDiagonalGreenFactor C σ hSmooth L G P Q =
      m5MultiplicativeGreen C σ hSmooth L G P Q := by
  classical
  by_cases h : P ≠ Q
  · simp [m5OffDiagonalGreenFactor,m5MultiplicativeGreen,
      m5FaltingsGreenLog,m5GreenExtend,h]
  · simp [m5OffDiagonalGreenFactor,m5MultiplicativeGreen,h]

@[simp] theorem m5OffDiagonalGreenFactor_self
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P : ComplexRationalPoint C σ) :
    m5OffDiagonalGreenFactor C σ hSmooth L G P P = 0 := by
  classical
  simp [m5OffDiagonalGreenFactor]

/-- Off-diagonal strict positivity, proved from the literal exponential. -/
theorem m5OffDiagonalGreenFactor_pos
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    0 < m5OffDiagonalGreenFactor C σ hSmooth L G P Q := by
  classical
  simp only [m5OffDiagonalGreenFactor, dif_pos hPQ]
  exact Real.exp_pos _

/-- Symmetry of the positive multiplicative Green factor is derived
from the ALREADY AVAILABLE M5 Green symmetry theorem. -/
theorem m5OffDiagonalGreenFactor_symm
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) :
    m5OffDiagonalGreenFactor C σ hSmooth L G P Q =
      m5OffDiagonalGreenFactor C σ hSmooth L G Q P := by
  classical
  by_cases h : P = Q
  · subst Q
    rfl
  · simp only [m5OffDiagonalGreenFactor, dif_pos h,
      dif_pos (Ne.symm h)]
    exact congrArg (fun x : ℝ => Real.exp (-x))
      (G.green_symm P Q h (Ne.symm h)).symm

/-- The source's exact logarithmic relation on DISTINCT points.
This is a definitional log-exp identity, not a claim that the
singular distributional Green PDE has been proved. -/
theorem m5OffDiagonalGreenFactor_log
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    Real.log (m5OffDiagonalGreenFactor C σ hSmooth L G P Q) =
      -G.green ⟨(P, Q), hPQ⟩ := by
  classical
  simp only [m5OffDiagonalGreenFactor, dif_pos hPQ, Real.log_exp]

/-- The explicit finite reduced-divisor metric factor on ACTUAL
complex rational points, obtained by INSTANTIATING the existing
Green-product theorem. No free kernel and no free metric scalar
are added here. -/
noncomputable def m5FiniteGreenMetricFactor
    (G : M5ArakelovGreenData C σ hSmooth L)
    (S : Finset (ComplexRationalPoint C σ)) : ℝ := by
  classical
  exact reducedGreenProductScale
    (m5OffDiagonalGreenFactor C σ hSmooth L G) S

/-- Strict positivity of the finite factor. -/
theorem m5FiniteGreenMetricFactor_pos
    (G : M5ArakelovGreenData C σ hSmooth L)
    (S : Finset (ComplexRationalPoint C σ)) :
    0 < m5FiniteGreenMetricFactor C σ hSmooth L G S := by
  classical
  exact reducedGreenProductScale_pos _ _

/-- Actual M5 Green symmetry and off-diagonal exponential positivity
supply ALL scalar assumptions of the finite insertion metric theorem.
The original geometric point-fibre isometry is NOT a hypothesis. -/
theorem m5FiniteGreenMetricFactor_insert
    (G : M5ArakelovGreenData C σ hSmooth L)
    (S : Finset (ComplexRationalPoint C σ))
    (P : ComplexRationalPoint C σ) (hP : P ∉ S) :
    m5FiniteGreenMetricFactor C σ hSmooth L G (insert P S) =
      m5FiniteGreenMetricFactor C σ hSmooth L G S *
        (∏ Q ∈ S, m5OffDiagonalGreenFactor C σ hSmooth L G P Q) := by
  classical
  exact reducedGreenProductScale_insert
    (m5OffDiagonalGreenFactor C σ hSmooth L G)
    (m5OffDiagonalGreenFactor_symm C σ hSmooth L G)
    (m5OffDiagonalGreenFactor_pos C σ hSmooth L G)
    S P hP

/-- The same insertion factor is the EXPONENTIAL OF THE ALREADY
CONSTRUCTED M5 EXTENDED GREEN KERNEL. The extension is only
evaluated away from the diagonal because P∉S. -/
theorem m5FiniteGreenMetricFactor_insert_greenExtend
    (G : M5ArakelovGreenData C σ hSmooth L)
    (S : Finset (ComplexRationalPoint C σ))
    (P : ComplexRationalPoint C σ) (hP : P ∉ S) :
    m5FiniteGreenMetricFactor C σ hSmooth L G (insert P S) =
      m5FiniteGreenMetricFactor C σ hSmooth L G S *
        (∏ Q ∈ S, Real.exp (-(m5GreenExtend C σ G.green P Q))) := by
  rw [m5FiniteGreenMetricFactor_insert C σ hSmooth L G S P hP]
  congr 1
  apply Finset.prod_congr rfl
  intro Q hQ
  have hPQ : P ≠ Q := by
    intro h
    subst Q
    exact hP hQ
  simp only [m5OffDiagonalGreenFactor, m5GreenExtend,
    dif_pos hPQ]

/-- On a two-point reduced divisor the actual M5-derived factor is
exp(-g(P,Q)), with the right SIGN from Faltings's convention. -/
theorem m5FiniteGreenMetricFactor_pair
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    m5FiniteGreenMetricFactor C σ hSmooth L G (insert P {Q}) =
      Real.exp (-G.green ⟨(P, Q), hPQ⟩) := by
  classical
  have h := reducedGreenProductScale_pair
    (m5OffDiagonalGreenFactor C σ hSmooth L G)
    (m5OffDiagonalGreenFactor_symm C σ hSmooth L G)
    (m5OffDiagonalGreenFactor_pos C σ hSmooth L G)
    P Q hPQ
  change m5FiniteGreenMetricFactor C σ hSmooth L G (insert P {Q}) =
    m5OffDiagonalGreenFactor C σ hSmooth L G P Q at h
  rw [h]
  simp only [m5OffDiagonalGreenFactor, dif_pos hPQ]

end ArithCoh.Faltings.Calculus
