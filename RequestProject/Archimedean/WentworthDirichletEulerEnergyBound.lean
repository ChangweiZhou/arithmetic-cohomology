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
local instance dirichletEulerEnergyBoundMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletEulerEnergyBoundBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth

local instance dirichletEulerEnergyBoundNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    NormedSpace ℂ (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H) :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)

/-- For ANY Euler minimizer with prescribed ORIGINAL scalar-area
disk values, the original completed Dolbeault derivative norm
does not exceed the derivative norm of the prescribed datum.
No abstract minimizer uniqueness or graph coercivity is assumed. -/
theorem complexFibreScalarDirichletEuler_derivative_norm_le
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (f g : complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
    (hg : g - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
       C σ hSmooth P A j a,
         inner ℂ (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H g)
           (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
             (w : complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)) = 0) :
    ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H g‖ ≤
      ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H f‖ := by
  let V := complexFibreScalarDirichletVariations
    C σ hSmooth P A j a
  have hZeroVar :
      (0 : complexFibreIntegratedGlobalGraph C σ hSmooth O P A H) - 0 ∈ V := by
    simp
  have hZeroEuler : ∀ w : V,
      inner ℂ (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
          (0 : complexFibreIntegratedGlobalGraph C σ hSmooth O P A H))
        (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
          (w : complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)) = 0 := by
    intro w
    simp
  have hBound :=
    complexFibreScalarDirichletEuler_derivative_sub_norm_le
      C σ hSmooth P A j a f 0 g 0 hg hZeroVar hEuler hZeroEuler
  simpa only [sub_zero] using hBound

end ArithCoh.Archimedean
end
