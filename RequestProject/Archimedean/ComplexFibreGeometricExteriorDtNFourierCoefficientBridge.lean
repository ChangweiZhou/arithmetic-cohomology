module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierDefect
public import RequestProject.Archimedean.WentworthRealFourierHaarTests
public import RequestProject.Archimedean.WentworthGeometricNormalLongitudinal
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRelationSymmetry

set_option autoImplicit false

/-!
# TRUE geometric DtN−|D| Fourier coefficient on the compact complex fibre

Each coefficient is computed first in the actual two-sided Fourier basis
of Haar L², then represented by the original globally smooth harmonic
exterior scalar's angular test integral. No bounded Q, graph-domain
identification, or unproved normal trace extension is used.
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
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricFourierCoefficientTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- On the ORIGINAL geometric smooth exterior domain, the n-th actual
complex Fourier coefficient of Q_geom is the n-th geometric normal
coefficient minus |n| times the original real boundary value.
The exact signed Fourier multiplier is the already constructed |D|. -/
theorem complexFibreActualExteriorDtNFourierDefect_coeff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain)
    (n : ℤ) :
    coeff (complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j b hBj v) n =
    coeff ((((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj) v : E) : HC)) n -
      (frequency n : ℂ) * coeff (((v : E) : HC)) n := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  change coeff ((((T v : E) : HC) -
      absD (complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j b hBj v))) n = _
  rw [coeff_sub_genuine, coeff_absD]
  rfl

/-- The full genuine geometric Fourier defect Q has zero constant
coefficient on EVERY original smooth harmonic exterior boundary datum.
The constant mode is retained in the boundary value, but killed
by both the true global compact-exterior normal and |D|. -/
theorem complexFibreActualExteriorDtNFourierDefect_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    coeff (complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j b hBj v) 0 = 0 := by
  rw [complexFibreActualExteriorDtNFourierDefect_coeff]
  simpa only [frequency_zero, Complex.ofReal_zero, zero_mul, sub_zero]
    using complexFibreActualExteriorRealDtNRealOperator_normal_mean_zero
      C σ hSmooth P A j b hBj v

/-- The original compact-surface harmonic exterior witness explicitly
realizes the signed Fourier coefficients of the TRUE geometric
Q_geom by the transported cosine and sine Robin integrals.
The witness is required to be the SAME original globally smooth
real harmonic exterior that generates the original DtN graph:
there is no abstract Q or invented representation. -/
theorem complexFibreActualExteriorDtNFourierDefect_coeff_original_realTests
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain)
    (n : ℤ) :
    ∃ (F : complexFibreSmoothScalarSubmodule C σ hSmooth) (r : ℝ),
      r < b ∧
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
      let u := logPullback (complexFibreScalarRealDiskField
        C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth F) j b hBj)
      coeff (complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j b hBj v) n =
        (((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u Complex.reCLM n b : ℝ) : ℂ) -
        Complex.I * (((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u Complex.imCLM n b : ℝ) : ℂ) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hp : ((((v : E) : HC)), (((T v : E) : HC))) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
    have h := LinearPMap.mem_graph T v
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  obtain ⟨a, r, har, hrb, F, hF, htrace, hnormal⟩ := hp
  refine ⟨F, r, hrb, hF, ?_⟩
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F
  let u₀ := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let u := logPullback u₀
  have hreal : ∀ p, (f.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F
  have hu₀ : ContDiff ℝ 2 u₀ :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hu : ContDiff ℝ 2 u := contDiff_logPullback hu₀
  have hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
      (2 * Real.pi) := logPullback_periodic u₀
  have hInput : (((v : E) : HC)) = boundaryTrace u hu hper b := by
    calc
      _ = complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F := htrace
      _ = complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj f :=
          complexFibreSmoothScalarRealCircleTraceAt_realPart
            C σ hSmooth j b hBj F
      _ = roundDiskTrace u₀ hu₀ b :=
          complexFibreRealSmoothTrace_eq_roundDisk
            C σ hSmooth f hreal j b hBj
      _ = boundaryTrace u hu hper b := rfl
  have hOutput : (((T v : E) : HC)) =
      -(longitudinalTrace u hu hper b) := by
    calc
      _ = complexFibreSmoothExteriorScaledNormalAt
            C σ hSmooth j b hBj f := hnormal
      _ = -(longitudinalTrace u hu hper b) :=
          complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal
            C σ hSmooth j b hBj f
  change coeff (complexFibreActualExteriorDtNFourierDefect
    C σ hSmooth P A j b hBj v) n = _
  calc
    coeff (complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j b hBj v) n =
        coeff (((T v : E) : HC)) n -
          (frequency n : ℂ) * coeff (((v : E) : HC)) n :=
      complexFibreActualExteriorDtNFourierDefect_coeff
        C σ hSmooth P A j b hBj v n
    _ = coeff (-(longitudinalTrace u hu hper b) -
          (frequency n : ℂ) • boundaryTrace u hu hper b) n := by
      rw [hInput, hOutput, coeff_sub_genuine, coeff_smul]
    _ = _ := coeff_radialRobinTrace_eq_realTests u hu hper b n

end ArithCoh.Archimedean
end
