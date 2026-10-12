module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletStability

set_option autoImplicit false

/-!
# Every ACTUAL Euler minimizer obeys the geometric energy bound

The existing Dirichlet existence theorem produced *one* minimizer
with norm control, while the original finite-mode-support
construction chooses another existential witness.

This module eliminates that mismatch: the exact original Euler
orthogonality and disk-vanishing constraint force the energy
bound for EVERY actual Euler solution with those boundary values.
The proof invokes the previously established nonexpansiveness of
two original constrained Euler solutions, comparing to the zero
solution for the zero boundary datum.

This makes the fixed-outer-circle trace estimate available to the
SAME original Euler witness with finite inner Fourier support;
no uniqueness or new PDE assumption is needed.

Source-only candidate; no Lean/lake compilation or audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance dirichletEulerEnergyBoundTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local instance dirichletEulerEnergyBoundNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- For ANY Euler minimizer with prescribed ORIGINAL scalar-area
disk values, the original completed Dolbeault derivative norm
does not exceed the derivative norm of the prescribed datum.
No abstract minimizer uniqueness or graph coercivity is assumed. -/
theorem complexFibreScalarDirichletEuler_derivative_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (f g : G)
    (hg : g - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
       C σ hSmooth P A j a,
         inner ℂ (D g) (D (w : G)) = 0) :
    ‖D g‖ ≤ ‖D f‖ := by
  let V := complexFibreScalarDirichletVariations
    C σ hSmooth P A j a
  have hZeroVar : (0 : G) - 0 ∈ V := by
    simpa using (V.zero_mem)
  have hZeroEuler : ∀ w : V,
      inner ℂ (D (0 : G)) (D (w : G)) = 0 := by
    intro w
    simp
  have hBound :=
    complexFibreScalarDirichletEuler_derivative_sub_norm_le
      C σ hSmooth P A j a
      f (0 : G) g (0 : G) hg hZeroVar hEuler hZeroEuler
  simpa only [sub_zero] using hBound

end ArithCoh.Archimedean
end
