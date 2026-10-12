module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorTwoCircleFourier
public import RequestProject.Archimedean.ComplexFibreSmoothNormalTraceCutoffIndependence
public import RequestProject.Archimedean.WentworthGeometricNormalLongitudinal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

/-!
# Original geometric exterior DtN — exact two-circle normal coefficient

For ONE original smooth real harmonic scalar on the actual compact
complex curve, the true inner scaled exterior normal, true inner
circle trace, and true outer circle trace satisfy a literal equation
in the original two-sided complex probability-Haar Fourier basis:

 sinh(m(b-a)) (N_a(f)_n - m f(a)_n)
   = m (exp(-m(b-a)) f(a)_n - f(b)_n),  m=|n|.

This is the SAME original geometric scalar and the SAME normal, not
an independently chosen Fourier model. The sign is fixed by the
original physical outward normal -exp(a)*d/dr = -d/d(log r).
The proof composes the existing exact harmonic two-Wronskian identity
with the ORIGINAL cutoff-independence of both value and derivative.

For n=0 this is 0=0 and does not purport to prove zero flux; the
separate original compact-exterior Stokes theorem supplies that.

SOURCE ONLY. No Lean/lake compilation, no CI and no axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance geometricExactTwoCircleNormalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- EXACT original geometric two-circle Dirichlet-to-Neumann formula:
the scaled EXTERIOR normal at the smaller circle, minus the true
signed-Fourier |D| action on its boundary value, is expressed
by TWO original boundary values of the SAME harmonic scalar.

In contrast to a formal Fourier multiplier statement, every object
here comes from the original compact Riemann surface, including the
outward normal at the true geometric circle and the outer trace
computed with the original chart cutoff. -/
theorem complexFibreRealHarmonicExterior_actualNormal_twoCircle_coeff_mul_sinh
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) (n : ℤ) :
    (Real.sinh (frequency n * (b-a)) : ℂ) *
      (coeff (complexFibreSmoothExteriorScaledNormalAt
          C σ hSmooth j a hAj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
       (frequency n : ℂ) *
         coeff (complexFibreSmoothScalarRealCircleTraceAt
           C σ hSmooth j a hAj
           (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n) =
    (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n) := by
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let u₀ := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
  let hu₀ := complexFibreScalarRealDiskField_smooth C σ hSmooth f₀ j b hBj
  let u := logPullback u₀
  let hu := contDiff_logPullback hu₀
  let hp := logPullback_periodic u₀
  have hf :
      (∀ p, (f₀.val p).im = 0) ∧
      (∀ p, p ∉
        (complexFibreLineFrameChart C σ hSmooth O j).symm ''
          Metric.ball (0 : ℂ) (Real.exp a) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f₀).val p = 0) :=
    (mem_complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a f₀).mp f.property
  have hHarm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi),
      laplace u p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A f₀ hf.1 j a b hab hBj hf.2
  have hRaw :=
    collarRobinRemainder_twoCircle_coeff_mul_sinh
      u hu hp a b hab hHarm n
  have hAtA :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j a hAj f₀ =
      boundaryTrace u hu hp a := by
    have hCut :=
      complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
        C σ hSmooth f₀ j a b hab hAj hBj
    rw [complexFibreSmoothScalarRealPart_eq_self
      C σ hSmooth f₀ hf.1] at hCut
    change complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j a hAj f₀ =
      roundDiskTrace u₀ hu₀ a at hCut
    exact hCut
  have hAtB :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f₀ =
      boundaryTrace u hu hp b := by
    have h := complexFibreRealSmoothTrace_eq_roundDisk
      C σ hSmooth f₀ hf.1 j b hBj
    change complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj f₀ = roundDiskTrace u₀ hu₀ b at h
    exact h
  have hNormalA :
      complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j a hAj f₀ =
      -(longitudinalTrace u hu hp a) := by
    rw [complexFibreSmoothExteriorScaledNormalAt_cutoff_eq
      C σ hSmooth f₀ hf.1 j a b hab hAj hBj]
    exact exteriorScaledNormal_eq_neg_longitudinalTrace u₀ hu₀ a
  have hDefect :
      coeff (complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j a hAj f₀) n -
      (frequency n : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj f₀) n =
      coeff (collarRobinRemainder u hu hp a) n := by
    rw [hNormalA, hAtA]
    unfold collarRobinRemainder
    rw [coeff_sub_genuine, coeff_absD]
    rfl
  calc
    _ = (Real.sinh (frequency n * (b-a)) : ℂ) *
      coeff (collarRobinRemainder u hu hp a) n := by rw [hDefect]
    _ = (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff (boundaryTrace u hu hp a) n -
        coeff (boundaryTrace u hu hp b) n) := hRaw
    _ = _ := by rw [← hAtA, ← hAtB]

/-- The nonzero signed Fourier coefficients of the ORIGINAL
geometric DtN correction are determined exactly by the two
physical original harmonic boundary-value traces.
The zero mode is handled separately by global Stokes. -/
theorem complexFibreRealHarmonicExterior_actualNormal_twoCircle_coeff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) (n : ℤ) (hn : n ≠ 0) :
    coeff (complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j a hAj
        (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
      (frequency n : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n =
    (frequency n / Real.sinh (frequency n * (b-a)) : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n) := by
  have hm : 0 < frequency n := by
    have hm0 : frequency n ≠ 0 :=
      (frequency_eq_zero n).not.mpr hn
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hm0)
  have hs : 0 < Real.sinh (frequency n * (b-a)) :=
    Real.sinh_pos_iff.mpr (mul_pos hm (sub_pos.mpr hab))
  let lhs : ℂ :=
      coeff (complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j a hAj
        (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
      (frequency n : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n
  let rhs : ℂ :=
      (frequency n : ℂ) *
        ((Real.exp (-(frequency n * (b-a))) : ℂ) *
          coeff (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j a hAj
            (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
          coeff (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj
            (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n)
  have h : (Real.sinh (frequency n * (b-a)) : ℂ) * lhs = rhs :=
    complexFibreRealHarmonicExterior_actualNormal_twoCircle_coeff_mul_sinh
      C σ hSmooth P A j a b hab.le hAj hBj f n
  have hne : (Real.sinh (frequency n * (b-a)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hDiv : lhs = rhs / (Real.sinh (frequency n * (b-a)) : ℂ) :=
    (eq_div_iff hne).mpr (by
      calc
        _ = (Real.sinh (frequency n * (b-a)) : ℂ) * lhs :=
          mul_comm _ _
        _ = rhs := h)
  change lhs =
    (frequency n / Real.sinh (frequency n * (b-a)) : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n -
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) n)
  rw [hDiv]
  dsimp only [rhs]
  push_cast
  ring

end ArithCoh.Archimedean
end
