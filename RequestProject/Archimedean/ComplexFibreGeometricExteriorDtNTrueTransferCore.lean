module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorTwoCircleNormalIdentity
public import RequestProject.Archimedean.ComplexFibreExteriorContinuationOriginalSmoothAgreement
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealBoundedFourier
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierCoefficientBridge

set_option autoImplicit false

/-!
# Actual compact-fibre DtN defect: exact Fourier formula on its REAL core

For every datum in the ORIGINAL smooth geometric exterior DtN
domain, the correction Q_geom=Lambda_geom-|D| is given modewise by
the true two-circle Wronskian formula, with its outer trace
represented by the ORIGINAL geometrically constructed bounded
outer restriction E_R^{-1}:

 sinh(|n|(b-a)) Q_geom(v)_n
   = |n|(exp(-|n|(b-a)) v_n - (E_R^{-1}v)_n).

This uses the SAME original smooth global harmonic representative
to connect three objects: original normal, original inner trace
and original outer trace. It does not assume a Fourier relation
for any freely chosen exterior normal. The zero-frequency
equation is 0=0 and separately inherits Stokes' exact zero flux.

The next producer must extend this identity through the actual
real-Haar L² density and construct both diagonal Fourier factors.
SOURCE ONLY. No Lean/lake compilation or axiom audit.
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

local instance actualTransferCoreTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The original geometrically constructed bounded normal correction
satisfies the exact signed-Haar two-circle identity on EVERY
original smooth harmonic exterior DtN datum, with NO independently
postulated outer trace operator or normal.

There are two signs per positive frequency; n is any integer.
The equation retains n=0, where zero-flux is proved separately. -/
theorem complexFibreActualExteriorBoundedFourierDefectReal_core_twoCircle
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
       C σ hSmooth P A j a hAj).domain) (n : ℤ) :
    (Real.sinh (frequency n * (b-a)) : ℂ) *
       coeff (((complexFibreActualExteriorBoundedFourierDefectReal
         C σ hSmooth P A j a b hab hAj hBj (v : E) : E) : HC)) n =
    (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff (((v : E) : HC)) n -
        coeff (((complexFibreExteriorContinuationFullRealEndomorphism
          C σ hSmooth P A j a b hab.le hBj (v : E) : E) : HC)) n) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let Q := complexFibreActualExteriorBoundedFourierDefectReal
    C σ hSmooth P A j a b hab hAj hBj
  let R := complexFibreExteriorContinuationFullRealEndomorphism
    C σ hSmooth P A j a b hab.le hBj
  have hGraph : (((v : E) : HC), ((T v : E) : HC)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j a hAj := by
    have h := LinearPMap.mem_graph T v
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  obtain ⟨d, r, hdr, hra, F, hF, hTrace, hNormal⟩ := hGraph
  let fR := complexFibreSmoothScalarRealPart C σ hSmooth F
  have hFAt : fR ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a :=
    complexFibreRealHarmonicExteriorSpace_mono
      C σ hSmooth P A j r a hra.le fR hF
  let f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a := ⟨fR, hFAt⟩
  have hIn : (((v : E) : HC)) =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j a hAj fR :=
    hTrace.trans
      (complexFibreSmoothScalarRealCircleTraceAt_realPart
        C σ hSmooth j a hAj F)
  have hOut :
      ((R (v : E) : E) : HC) =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj fR :=
    complexFibreExteriorContinuationFullRealEndomorphism_of_originalSmooth
      C σ hSmooth P A j a b hab.le hAj hBj f (v : E) hIn
  have hQ :
      coeff ((Q (v : E) : E) : HC) n =
      coeff ((T v : E) : HC) n -
        (frequency n : ℂ) * coeff (((v : E) : HC)) n := by
    rw [complexFibreActualExteriorBoundedFourierDefectReal_apply,
      complexFibreActualExteriorBoundedFourierDefect_ofCore]
    exact complexFibreActualExteriorDtNFourierDefect_coeff
      C σ hSmooth P A j a hAj v n
  have hOriginal :=
    complexFibreRealHarmonicExterior_actualNormal_twoCircle_coeff_mul_sinh
      C σ hSmooth P A j a b hab.le hAj hBj f n
  calc
    _ = (Real.sinh (frequency n * (b-a)) : ℂ) *
      (coeff ((T v : E) : HC) n -
         (frequency n : ℂ) * coeff (((v : E) : HC)) n) := by
           rw [hQ]
    _ = (Real.sinh (frequency n * (b-a)) : ℂ) *
      (coeff (complexFibreSmoothExteriorScaledNormalAt
          C σ hSmooth j a hAj fR) n -
       (frequency n : ℂ) *
          coeff (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j a hAj fR) n) := by
              rw [hNormal, hIn]
    _ = (frequency n : ℂ) *
      ((Real.exp (-(frequency n * (b-a))) : ℂ) *
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj fR) n -
        coeff (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj fR) n) := hOriginal
    _ = _ := by rw [← hIn, ← hOut]

end ArithCoh.Archimedean
end
