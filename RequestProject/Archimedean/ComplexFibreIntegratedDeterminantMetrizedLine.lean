module

public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantSpectralNorm
public import RequestProject.Archimedean.M5DeltaDefect

/-! The actual integrated cohomology determinant supplies the two generator
norms used for the twelfth-power determinant slot in the M5 scalar-line model.
Both generators come from the same nonzero vector of det H0 tensor (det H1) dual.
The L2 norm uses the proved integrated A H pairing and weak quotient metric;
the spectral norm uses the complete degree-one spectral normalization.

The identity defect is independent of the chosen determinant vector. This
constructs only the L2/spectral determinant and their relative defect. It
does not construct the DRR right-hand line, its isomorphism, a GAGA or integral
lattice identification, or the universal Deligne comparison. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDeterminantMetrizedLinePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "l2Norm" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "spectralNorm" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H
local notation "logScale" => complexFibreIntegratedCohomologySpectralLogScale C σ hSmooth L P A H
local notation "zeta1" => complexFibreIntegratedFullOneSpectralZeta C σ hSmooth L P A H

theorem complexFibreIntegratedCohomologyDeterminantNorm_pos {t : DetH} (ht : t ≠ 0) :
    0 < l2Norm t := by
  apply lt_of_le_of_ne
    (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H t)
  exact fun hz => ht ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero
    C σ hSmooth L P A H t).mp hz.symm)

/-- The M5 generator is the twelfth tensor power of the specified actual
determinant vector, measured in the accepted integrated L2 norm. -/
def complexFibreIntegratedDeterminantL2MetrizedLine12 (t : DetH) (ht : t ≠ 0) :
    M5MetrizedLine where
  genNorm := l2Norm t ^ 12
  genNorm_pos := pow_pos
    (complexFibreIntegratedCohomologyDeterminantNorm_pos C σ hSmooth L P A H ht) 12

/-- The same actual determinant generator, measured in the constructed
degree-one spectral norm before taking its twelfth tensor power. -/
def complexFibreIntegratedDeterminantSpectralMetrizedLine12 (t : DetH) (ht : t ≠ 0) :
    M5MetrizedLine where
  genNorm := spectralNorm t ^ 12
  genNorm_pos := pow_pos
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P A H ht) 12

@[simp] theorem complexFibreIntegratedDeterminantL2MetrizedLine12_genNorm
    (t : DetH) (ht : t ≠ 0) :
    (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P A H t ht).genNorm =
      l2Norm t ^ 12 := rfl

@[simp] theorem complexFibreIntegratedDeterminantSpectralMetrizedLine12_genNorm
    (t : DetH) (ht : t ≠ 0) :
    (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P A H t ht).genNorm =
      spectralNorm t ^ 12 := rfl

/-- The sign is pinned by the identity from the spectral metric to the L2
metric: its defect is the positive logarithm of the spectral/L2 ratio. -/
theorem complexFibreIntegratedDeterminantMetrizedLine12_defect
    (t : DetH) (ht : t ≠ 0) :
    m5NormDefect
      (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P A H t ht)
      (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P A H t ht) 1 =
      12 * logScale := by
  have hn : l2Norm t ≠ 0 := ne_of_gt
    (complexFibreIntegratedCohomologyDeterminantNorm_pos C σ hSmooth L P A H ht)
  have hq : spectralNorm t ≠ 0 := ne_of_gt
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P A H ht)
  have hratio : Real.log (spectralNorm t / l2Norm t) = logScale :=
    (complexFibreIntegratedCohomologySpectralNorm_log_ratio C σ hSmooth L P A H ht).trans
      (complexFibreIntegratedCohomologySpectralLogScale_eq_deriv C σ hSmooth L P A H).symm
  calc
    _ = 12 * Real.log (spectralNorm t / l2Norm t) := by
      change -Real.log (‖(1 : ℂ)‖ * l2Norm t ^ 12 / spectralNorm t ^ 12) = _
      rw [norm_one, one_mul, Real.log_div (pow_ne_zero 12 hn) (pow_ne_zero 12 hq),
        Real.log_pow, Real.log_pow, Real.log_div hq hn]
      ring
    _ = 12 * logScale := by rw [hratio]

/-- The actual degree-one zeta derivative supplies the twelfth-power anomaly
slot, without a free torsion parameter or a genus-only constant. -/
theorem complexFibreIntegratedDeterminantMetrizedLine12_defect_eq_deriv
    (t : DetH) (ht : t ≠ 0) :
    m5NormDefect
      (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P A H t ht)
      (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P A H t ht) 1 =
      6 * (deriv zeta1 0).re := by
  rw [complexFibreIntegratedDeterminantMetrizedLine12_defect,
    complexFibreIntegratedCohomologySpectralLogScale_eq_deriv]
  ring

/-- Changing the nonzero actual generator changes the two scalar-line
weights together and leaves their identity defect unchanged. -/
theorem complexFibreIntegratedDeterminantMetrizedLine12_defect_generator_independent
    (t u : DetH) (ht : t ≠ 0) (hu : u ≠ 0) :
    m5NormDefect
      (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P A H t ht)
      (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P A H t ht) 1 =
    m5NormDefect
      (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P A H u hu)
      (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P A H u hu) 1 := by
  rw [complexFibreIntegratedDeterminantMetrizedLine12_defect,
    complexFibreIntegratedDeterminantMetrizedLine12_defect]

end ArithCoh.Archimedean
