module

public import RequestProject.Archimedean.WentworthHarmonicCollarRemainder
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierCutoffTransport
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic

set_option autoImplicit false

/-!
# Original compact-fibre geometric exterior Robin remainder: two-circle L² bound

One ORIGINAL globally smooth real harmonic exterior scalar produces
its TRUE scaled normal-minus-|D| remainder at each of two distinct
geometric circles. The previous genuine compact-chart cutoff
independence identifies the physical inner-circle remainder with
the one computed using the outer cutoff; the original exterior
Laplacian theorem gives the literal harmonic collar PDE.

The resulting L² inequality is UNCONDITIONAL for this smooth harmonic
exterior field. It controls the INNER Robin remainder by the OUTER
Robin remainder, not yet by the original boundary value itself.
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

local instance geometricCollarRemainderTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The genuine complex Haar Fourier remainder at an original physical
circle is INDEPENDENT of whether the constructed smooth auxiliary
Cartesian field uses the inner or outer cutoff. This follows from
the earlier actual cutoff theorem for both real Fourier components,
not from an assumed geometric DtN extension. -/
theorem complexFibreRealHarmonicExterior_collarRemainder_cutoff_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) :
    let uA := complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j a hAj
    let uB := complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
    collarRobinRemainder (logPullback uA)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j a hAj))
      (logPullback_periodic uA) a =
    collarRobinRemainder (logPullback uB)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj))
      (logPullback_periodic uB) a := by
  dsimp only
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let uA := complexFibreScalarRealDiskField C σ hSmooth f₀ j a hAj
  let uB := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
  let vA := logPullback uA
  let vB := logPullback uB
  have huA : ContDiff ℝ 2 vA :=
    contDiff_logPullback (complexFibreScalarRealDiskField_smooth C σ hSmooth f₀ j a hAj)
  have huB : ContDiff ℝ 2 vB :=
    contDiff_logPullback (complexFibreScalarRealDiskField_smooth C σ hSmooth f₀ j b hBj)
  have hpA : ∀ t, Function.Periodic (fun θ => vA (t, θ))
      (2 * Real.pi) := logPullback_periodic uA
  have hpB : ∀ t, Function.Periodic (fun θ => vB (t, θ))
      (2 * Real.pi) := logPullback_periodic uB
  have hr := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a f₀).mp f.property
  apply coeff_ext
  intro n
  have hRe := complexFibreScalarRealDiskField_fourierRobin_cutoff_eq
    C σ hSmooth f₀ hr.1 j a b hab hAj hBj Complex.reCLM n
  have hIm := complexFibreScalarRealDiskField_fourierRobin_cutoff_eq
    C σ hSmooth f₀ hr.1 j a b hab hAj hBj Complex.imCLM n
  change coeff (collarRobinRemainder vA huA hpA a) n =
    coeff (collarRobinRemainder vB huB hpB a) n
  rw [collarRobinRemainder_coeff_realTests vA huA hpA a n,
    collarRobinRemainder_coeff_realTests vB huB hpB a n,
    hRe, hIm]

/-- GENUINE L² geometric smoothing estimate for two distinct physical
circle cutoffs on the SAME original smooth harmonic exterior. The
outer forcing is the actual outer normal-minus-|D| remainder, not
an abstract Fourier coefficient array or assumed bounded Q. -/
theorem complexFibreRealHarmonicExterior_collarRemainder_norm_le_outer
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) :
    let uA := complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j a hAj
    let uB := complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
    ‖collarRobinRemainder (logPullback uA)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j a hAj))
      (logPullback_periodic uA) a‖ ≤
    ‖collarRobinRemainder (logPullback uB)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj))
      (logPullback_periodic uB) b‖ := by
  dsimp only
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let uA := complexFibreScalarRealDiskField C σ hSmooth f₀ j a hAj
  let uB := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
  let vA := logPullback uA
  let vB := logPullback uB
  have hvB : ContDiff ℝ 2 vB :=
    contDiff_logPullback (complexFibreScalarRealDiskField_smooth C σ hSmooth f₀ j b hBj)
  have hpB : ∀ t, Function.Periodic (fun θ => vB (t, θ))
      (2 * Real.pi) := logPullback_periodic uB
  have hf := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a f₀).mp f.property
  have hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi),
      laplace vB p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A f₀ hf.1 j a b hab hBj hf.2
  have hCutoff := complexFibreRealHarmonicExterior_collarRemainder_cutoff_eq
    C σ hSmooth P A j a b hab hAj hBj f
  calc
    ‖collarRobinRemainder vA
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth f₀ j a hAj))
      (logPullback_periodic uA) a‖ =
      ‖collarRobinRemainder vB hvB hpB a‖ := congrArg norm hCutoff
    _ ≤ ‖collarRobinRemainder vB hvB hpB b‖ :=
      collarRobinRemainder_norm_le_outer vB hvB hpB a b hab hharm


/-- A precise ORIGINAL-surface outer-data estimate with no hidden
elliptic hypothesis: the inner physical-circle remainder is controlled
by the literal outer normal trace plus the outer |D| boundary trace.
The only remaining step for an operator norm bound on Q_geom is to
control these quantities by the actual inner input boundary norm. -/
theorem complexFibreRealHarmonicExterior_collarRemainder_norm_le_outerData
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) :
    let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
    let uA := complexFibreScalarRealDiskField C σ hSmooth f₀ j a hAj
    let uB := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
    let vB := logPullback uB
    ‖collarRobinRemainder (logPullback uA)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth f₀ j a hAj))
      (logPullback_periodic uA) a‖ ≤
    ‖longitudinalTrace vB
       (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
         C σ hSmooth f₀ j b hBj))
       (logPullback_periodic uB) b‖ +
    ‖absD ⟨boundaryTrace vB
       (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
         C σ hSmooth f₀ j b hBj))
       (logPullback_periodic uB) b,
       boundaryTrace_mem_absDDomain vB
         (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
           C σ hSmooth f₀ j b hBj))
         (logPullback_periodic uB) b⟩‖ := by
  dsimp only
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let uA := complexFibreScalarRealDiskField C σ hSmooth f₀ j a hAj
  let uB := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
  let vB := logPullback uB
  let hvB := contDiff_logPullback (complexFibreScalarRealDiskField_smooth
    C σ hSmooth f₀ j b hBj)
  let hpB := logPullback_periodic uB
  calc
    ‖collarRobinRemainder (logPullback uA)
       (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
         C σ hSmooth f₀ j a hAj))
       (logPullback_periodic uA) a‖ ≤
       ‖collarRobinRemainder vB hvB hpB b‖ :=
      complexFibreRealHarmonicExterior_collarRemainder_norm_le_outer
        C σ hSmooth P A j a b hab hAj hBj f
    _ ≤ ‖longitudinalTrace vB hvB hpB b‖ +
        ‖absD ⟨boundaryTrace vB hvB hpB b,
          boundaryTrace_mem_absDDomain vB hvB hpB b⟩‖ :=
      collarRobinRemainder_norm_le_normal_and_H1 vB hvB hpB b

end ArithCoh.Archimedean
end
