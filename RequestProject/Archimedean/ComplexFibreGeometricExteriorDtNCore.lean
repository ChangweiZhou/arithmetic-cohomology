module

public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceFullDensity
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCircleGreen
public import RequestProject.Archimedean.ComplexFibreScalarExteriorNormalZero

set_option autoImplicit false

/-!
# The ORIGINAL geometric exterior normal on the actual dense smooth domain

Real trace density on the original punctured compact fibre was proved
from constrained Dirichlet minimizers and original chart tests.
This file advances the genuine DtN gate: it defines the actual
radius-scaled EXTERIOR outward normal of a globally smooth original
scalar, and derives its exact boundary Green pairing, nonnegativity
and zero-mean conservation for every original real harmonic exterior
field on a neighborhood of the target circle.

No abstract Fourier DtN symbol is supplied, no mean-zero condition is
imposed on the boundary VALUE, and the ORIGINAL compact exterior
energy, original area measure, and physical radius are retained.

A subsequent proof must establish that the normal depends only on
the boundary value (not on its smooth representative), before this
geometric trace-to-normal relation is called a single-valued DtN.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorDtNCoreTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance exteriorDtNCoreMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance exteriorDtNCoreBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- The ACTUAL radius-scaled exterior outward normal in the original
geometric circle Haar L² space, computed from the constructed
Cartesian disk field with outward normal of the EXTERIOR compact cap.
The sign is the NEGATIVE of the round disk outward normal. -/
def complexFibreSmoothExteriorScaledNormalAt
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : H :=
  (Real.exp b : ℂ) •
    (-roundDiskNormalTrace
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth
        C σ hSmooth f j b hBj) b)

/-- The REAL original scalar's completed smooth circle trace is
literally the genuine round-disk Haar trace of its original Cartesian
coordinate field, with no extra normalization or boundary operator. -/
theorem complexFibreRealSmoothTrace_eq_roundDisk
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f =
      roundDiskTrace
        (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
        (complexFibreScalarRealDiskField_smooth
          C σ hSmooth f j b hBj) b := by
  change roundDiskTrace
    (complexFibreScalarRealDiskField C σ hSmooth
      (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth
      (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj) b = _
  rw [complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f hf]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Original smooth harmonicity outside a SMALLER open disk implies
original smooth harmonicity outside the target circle's enclosing
closed disk. This is an ORIGINAL geometric set argument, not an
abstract Laplace-domain implication. -/
theorem complexFibreRealHarmonicExterior_laplacian_zero_outside_closedDisk
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r b : ℝ) (hrb : r < b)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r) :
    (∀ p, (f.val p).im = 0) ∧
      (∀ p, p ∉
          (complexFibreLineFrameChart C σ hSmooth O j).symm ''
            Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) := by
  obtain ⟨hreal, hharm⟩ :=
    (mem_complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r f).mp hf
  have hsub :
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp r) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) :=
    Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hrb.le)))
  refine ⟨hreal, ?_⟩
  intro p hp
  exact hharm p (fun hmem => hp (hsub hmem))

/-- Conservation of the actual geometric exterior normal's constant
Fourier coefficient on the ORIGINAL smooth real harmonic exterior.
No zero-mean constraint is applied to the original value trace. -/
theorem complexFibreSmoothExteriorScaledNormal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r b : ℝ) (hrb : r < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r) :
    coeff (complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj f) 0 = 0 := by
  obtain ⟨hreal, hzero⟩ :=
    complexFibreRealHarmonicExterior_laplacian_zero_outside_closedDisk
      C σ hSmooth P A j r b hrb f hf
  exact complexFibreSmoothScalar_exterior_normal_mean_zero
    C σ hSmooth P A f hreal j b hBj hzero

/-- Exact REAL quadratic Green identity for the original smooth
harmonic exterior: the product of 2π with the radius-scaled
Haar-L² boundary pairing equals FOUR times the original
compact-exterior scalar dbar energy integral.

This is the ORIGINAL geometric outgoing DtN energy form, derived
from actual global Green geometry and its actual exterior normal sign.
It is not assumed as an operator-compatibility hypothesis. -/
theorem complexFibreSmoothExteriorScaledNormal_green
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r b : ℝ) (hrb : r < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r) :
    (2 * Real.pi) *
      (inner ℂ
        (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj f)
        (complexFibreSmoothExteriorScaledNormalAt
          C σ hSmooth j b hBj f)).re =
      4 * (∫ p in
        ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
          Metric.closedBall (0 : ℂ) (Real.exp b))ᶜ,
        (complexFibreScalarFormEnergyDensity C σ hSmooth A
          (complexFibreGlobalScalarDbar C σ hSmooth f)).val p
        ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A).re := by
  obtain ⟨hreal, hzero⟩ :=
    complexFibreRealHarmonicExterior_laplacian_zero_outside_closedDisk
      C σ hSmooth P A j r b hrb f hf
  let u := complexFibreScalarRealDiskField
    C σ hSmooth f j b hBj
  let hu := complexFibreScalarRealDiskField_smooth
    C σ hSmooth f j b hBj
  have hTr := complexFibreRealSmoothTrace_eq_roundDisk
    C σ hSmooth f hreal j b hBj
  have hGreen :=
    complexFibreSmoothScalar_exterior_circle_green
      C σ hSmooth P A f hreal j b hBj hzero
  rw [hTr]
  change (2 * Real.pi) *
    (inner ℂ (roundDiskTrace u hu b)
      ((Real.exp b : ℂ) • (-roundDiskNormalTrace u hu b))).re = _
  rw [inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    (2 * Real.pi) *
      (Real.exp b * (inner ℂ (roundDiskTrace u hu b)
        (-roundDiskNormalTrace u hu b)).re) =
      (2 * Real.pi * Real.exp b) *
        (inner ℂ (roundDiskTrace u hu b)
          (-roundDiskNormalTrace u hu b)).re := by ring
    _ = _ := hGreen

/-- The actual original EXTERIOR scaled-normal quadratic form is
nonnegative on EVERY genuine original smooth real harmonic exterior.
This uses the original compact exterior's nonnegative area energy,
NOT a supplied positive DtN axiom or the disk's interior DtN. -/
theorem complexFibreSmoothExteriorScaledNormal_nonneg
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r b : ℝ) (hrb : r < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r) :
    0 ≤ (inner ℂ
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f)
      (complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj f)).re := by
  obtain ⟨hreal, hzero⟩ :=
    complexFibreRealHarmonicExterior_laplacian_zero_outside_closedDisk
      C σ hSmooth P A j r b hrb f hf
  rw [complexFibreRealSmoothTrace_eq_roundDisk
    C σ hSmooth f hreal j b hBj]
  exact complexFibreSmoothScalar_exterior_circle_nonneg
    C σ hSmooth P A f hreal j b hBj hzero

end ArithCoh.Archimedean
end
