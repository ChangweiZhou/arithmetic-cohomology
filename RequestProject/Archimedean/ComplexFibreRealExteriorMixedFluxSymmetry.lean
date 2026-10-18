module

public import RequestProject.Archimedean.ComplexFibreMixedRealDiskSymmetry
public import RequestProject.Archimedean.WentworthBilinearDiskTrace

set_option autoImplicit false

/-!
# Symmetry of the ACTUAL mixed boundary flux for original harmonic exteriors

The original global two-field Dolbeault Green identity, combined with
mixed compact-chart localization, gives symmetry of the real disk
mixed Laplacian integrals when both fields are harmonic OUTSIDE the
disk. This does not require either field to be harmonic INSIDE it.

The genuine bilinear disk Green theorem expresses the oriented
boundary flux as the sum of the symmetric mixed Cartesian gradient
integral and the mixed disk Laplacian term. We now cancel each
term in turn, obtaining equality of ACTUAL mixed boundary fluxes.

The current disk's radius is physical exp(b); no model Fourier
symbol or postulated exterior DtN pairing appears.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance mixedExteriorFluxTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

include P in
include P in
/-- Symmetry of the original mixed boundary-flux integrals for
two original globally smooth REAL scalars harmonic outside the
physical disk. The gradient contribution is symmetric pointwise;
the bulk Laplacian contribution is symmetric by the new genuine
mixed compact-global Green localization. -/
theorem complexFibreSmoothScalar_realExterior_mixedNormalFlux_symm
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hg : ∀ p, (g.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hfExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian
        C σ hSmooth A f).val p = 0)
    (hgExt : ∀ p, p ∉
      (complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b) →
      (complexFibreSmoothScalarLaplacian
        C σ hSmooth A g).val p = 0) :
    mixedNormalFlux
      (logPullback (complexFibreScalarRealDiskField
        C σ hSmooth f j b hBj))
      (logPullback (complexFibreScalarRealDiskField
        C σ hSmooth g j b hBj))
      (2 * Real.pi) b =
    mixedNormalFlux
      (logPullback (complexFibreScalarRealDiskField
        C σ hSmooth g j b hBj))
      (logPullback (complexFibreScalarRealDiskField
        C σ hSmooth f j b hBj))
      (2 * Real.pi) b := by
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let v := complexFibreScalarRealDiskField C σ hSmooth g j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hv : ContDiff ℝ 2 v :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth g j b hBj
  have hD : (∫ z in roundDisk b, u z * laplace v z) =
      ∫ z in roundDisk b, v z * laplace u z :=
    complexFibreSmoothScalar_realMixedDiskLaplace_symm
      C σ hSmooth P A f g hf hg j b hBj hfExt hgExt
  have hGrad : (∫ z in roundDisk b, mixedEnergy u v z) =
      ∫ z in roundDisk b, mixedEnergy v u z := by
    apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
    intro z _
    exact mixedEnergy_symm u v z
  have hgradCont : Continuous (mixedEnergy u v) :=
    ((contDiff_dx hu).continuous.mul
      (contDiff_dx hv).continuous).add
      ((contDiff_dy hu).continuous.mul
        (contDiff_dy hv).continuous)
  have hgradCont' : Continuous (mixedEnergy v u) :=
    ((contDiff_dx hv).continuous.mul
      (contDiff_dx hu).continuous).add
      ((contDiff_dy hv).continuous.mul
        (contDiff_dy hu).continuous)
  have hLaplacian (w : Plane → ℝ) (hw : ContDiff ℝ 2 w) :
      Continuous (laplace w) := by
    have hxx : Continuous (dx (dx w)) :=
      ((contDiff_dx hw).continuous_fderiv
        (by norm_num)).clm_apply continuous_const
    have hyy : Continuous (dy (dy w)) :=
      ((contDiff_dy hw).continuous_fderiv
        (by norm_num)).clm_apply continuous_const
    exact hxx.add hyy
  have hintGrad : IntegrableOn (mixedEnergy u v) (roundDisk b) :=
    hgradCont.continuousOn.integrableOn_compact (isCompact_roundDisk b)
  have hintGrad' : IntegrableOn (mixedEnergy v u) (roundDisk b) :=
    hgradCont'.continuousOn.integrableOn_compact (isCompact_roundDisk b)
  have hintLap : IntegrableOn (fun z => u z * laplace v z)
      (roundDisk b) :=
    (hu.continuous.mul (hLaplacian v hv)).continuousOn.integrableOn_compact
      (isCompact_roundDisk b)
  have hintLap' : IntegrableOn (fun z => v z * laplace u z)
      (roundDisk b) :=
    (hv.continuous.mul (hLaplacian u hu)).continuousOn.integrableOn_compact
      (isCompact_roundDisk b)
  have hF := roundDisk_bilinear_green hu hv b
  have hG := roundDisk_bilinear_green hv hu b
  rw [integral_add hintGrad hintLap] at hF
  rw [integral_add hintGrad' hintLap'] at hG
  change (∫ z in roundDisk b, mixedEnergy u v z) +
      (∫ z in roundDisk b, u z * laplace v z) =
      mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b at hF
  change (∫ z in roundDisk b, mixedEnergy v u z) +
      (∫ z in roundDisk b, v z * laplace u z) =
      mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) b at hG
  calc
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b =
      (∫ z in roundDisk b, mixedEnergy u v z) +
        (∫ z in roundDisk b, u z * laplace v z) := hF.symm
    _ = (∫ z in roundDisk b, mixedEnergy v u z) +
        (∫ z in roundDisk b, v z * laplace u z) := by rw [hGrad, hD]
    _ = mixedNormalFlux (logPullback v) (logPullback u)
        (2 * Real.pi) b := hG

end ArithCoh.Archimedean
end
