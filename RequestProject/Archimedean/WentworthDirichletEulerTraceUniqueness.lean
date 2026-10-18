module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletStability
public import RequestProject.Archimedean.ComplexFibreCompletedRadialDerivativeEnergy
public import RequestProject.Archimedean.ComplexFibreDirichletInnerRealTraceZero

set_option autoImplicit false

/-!
# Original geometric Dirichlet Euler solutions have UNIQUE exterior traces

The global completed scalar Dirichlet minimizer may be non-unique
as a graph element unless the scalar holomorphic kernel is separately
controlled. However the *geometric exterior real Haar traces* are
unique, with no global Poincare theorem or scalar-kernel theorem.

For two Euler solutions g₁ and g₂ with the SAME original disk data:
1. the already proved original Dirichlet stability lemma, applied to
   the same datum twice, forces D(g₁-g₂)=0;
2. the actual disk-vanishing variation gives zero completed real trace
   on a strictly inner physical circle;
3. the exact original radial trace-difference estimate in the
   derivative SEMINORM shows that their difference has zero trace
   at EVERY other circle contained in the same chart.

This identifies, in particular, the fixed-outer Haar-L² trace of the
Fourier-supported Euler solution with the already bounded arbitrary
Euler solution. No uniqueness of g as a global L² function is assumed.

Source-only proof, no Lean/lake compilation or kernel audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance dirichletEulerTraceUniquenessTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance dirichletEulerTraceUniquenessNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The original energy of the DIFFERENCE of any two constrained
Euler solutions for the same datum is ZERO. This is a genuine
original completed-graph statement, not a supplied uniqueness
assumption about global functions. -/
theorem complexFibreDirichletEuler_sameData_derivative_sub_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (f g₁ g₂ : G)
    (hv₁ : g₁ - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (hv₂ : g₂ - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (he₁ : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g₁) (D (w : G)) = 0)
    (he₂ : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g₂) (D (w : G)) = 0) :
    D (g₁ - g₂) = 0 := by
  have hs := complexFibreScalarDirichletEuler_derivative_sub_norm_le
    C σ hSmooth P A j a f f g₁ g₂ hv₁ hv₂ he₁ he₂
  have hle : ‖D (g₁ - g₂)‖ ≤ 0 := by
    simpa only [sub_self, map_zero, norm_zero] using hs
  have hnorm : ‖D (g₁ - g₂)‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  exact norm_eq_zero.mp hnorm

/-- Uniqueness of ACTUAL real boundary traces on ANY chart circle
radius c whose chart contains a strictly smaller circle d inside
the prescribed Dirichlet disk. It does not require c to lie
outside the disk; in particular it applies at the fixed outer
circle needed for the Wentworth Fourier-H² damping argument.

No uniqueness of the completed global graph minimizer is asserted. -/
theorem complexFibreDirichletEuler_sameData_outerRealTrace_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d a c : ℝ) (hda : d < a) (hdc : d < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f g₁ g₂ : G)
    (hv₁ : g₁ - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (hv₂ : g₂ - f ∈
      complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (he₁ : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g₁) (D (w : G)) = 0)
    (he₂ : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g₂) (D (w : G)) = 0) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j c hCj g₁ =
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j c hCj g₂ := by
  let hDj : Metric.closedBall (0 : ℂ) (Real.exp d) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hdc.le)).trans hCj
  let Tc := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j c hCj
  let Td := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j d hDj
  let v : G := g₁ - g₂
  have hV : v ∈ complexFibreScalarDirichletVariations
      C σ hSmooth P A j a := by
    have h := (complexFibreScalarDirichletVariations
      C σ hSmooth P A j a).sub_mem hv₁ hv₂
    convert h using 1 <;> abel
  have hInner : Td v = 0 :=
    complexFibreScalarDirichletVariation_innerRealTrace_zero
      C σ hSmooth P A j a d hda hDj v hV
  have hDer : D v = 0 :=
    complexFibreDirichletEuler_sameData_derivative_sub_zero
      C σ hSmooth P A j a f g₁ g₂ hv₁ hv₂ he₁ he₂
  have hRadial := complexFibreIntegratedRealCircleTrace_sub_derivative_sq_le
    C σ hSmooth P A j d c hdc hCj v
  have hSq : ‖Tc v - Td v‖ ^ 2 ≤ 0 := by
    simpa only [hDer, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero] using hRadial
  have hNorm : ‖Tc v - Td v‖ = 0 := by
    nlinarith [norm_nonneg (Tc v - Td v)]
  have hZero : Tc v = 0 := by
    have hh : Tc v - Td v = 0 := norm_eq_zero.mp hNorm
    rwa [hInner, sub_zero] at hh
  have hEq : Tc g₁ = Tc g₂ := by
    have hh := hZero
    change Tc (g₁ - g₂) = 0 at hh
    rw [map_sub, sub_eq_zero] at hh
    exact hh
  exact hEq

end ArithCoh.Archimedean
end
