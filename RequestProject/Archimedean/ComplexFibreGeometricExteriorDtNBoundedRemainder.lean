module

public import RequestProject.Archimedean.WentworthTwoCircleFourierNorm
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorTwoCircleFourier
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierCoefficientBridge
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNCollarRemainderBound
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRelationSymmetry

set_option autoImplicit false

/-!
# Genuine exterior geometric DtN remainder: uniform smooth-core L² estimate

THIS IS THE CRITICAL TWO-CIRCLE GEOMETRIC CONCLUSION. Rather than
postulating exterior elliptic normal regularity, the original
compact-surface harmonic field is tested against growing and decaying
real Fourier modes. This eliminates the unknown outer normal from
the Robin remainder. The existing original compact-exterior Stokes
identity removes frequency zero, the original circle Green estimate
contracts the OUTER boundary VALUE, and the complete two-sided
Fourier Parseval inequality gives a uniform bound on the ORIGINAL
geometric smooth harmonic-exterior domain.

This is not the statement that the MINIMAL closed DtN domain is the
maximal |D| domain. Such an operator domain comparison requires a
separate graph-core theorem and is not silently inferred here.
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
local instance geometricBoundedFourierTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The ACTUAL original smooth exterior geometric DtN Fourier
correction Q_geom = T - |D| is uniformly bounded by 2/width on
its existing dense smooth harmonic-exterior boundary domain.
The bound is not assumed and the two-sided Fourier norm is genuine
probability-Haar circle L². Every original representative can
be harmonic outside a smaller radius r<a; monotonicity lets the
same field be used in a positive-width physical collar [a,b]. -/
theorem complexFibreActualExteriorDtNFourierDefect_norm_le_twoCircle
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).domain) :
    ‖complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j a hAj v‖ ≤
      (2 / (b - a)) * ‖(((v : E) : HC))‖ := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  have hPair : ((((v : E) : HC)), (((T v : E) : HC))) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j a hAj := by
    have h := LinearPMap.mem_graph T v
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  obtain ⟨c, r, hcr, hra, F, hF, hInput, hOutput⟩ := hPair
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F
  have hfReal : ∀ p, (f.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F
  have hfHarm : f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a :=
    complexFibreRealHarmonicExteriorSpace_mono
      C σ hSmooth P A j r a hra.le f hF
  let fHarm : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a := ⟨f, hfHarm⟩
  let uA := complexFibreScalarRealDiskField C σ hSmooth f j a hAj
  let uB := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let huA := complexFibreScalarRealDiskField_smooth C σ hSmooth f j a hAj
  let huB := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  let wA := logPullback uA
  let wB := logPullback uB
  let hwA := contDiff_logPullback huA
  let hwB := contDiff_logPullback huB
  let hpA := logPullback_periodic uA
  let hpB := logPullback_periodic uB
  have hTraceA : (((v : E) : HC)) = boundaryTrace wA hwA hpA a := by
    calc
      _ = complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j a hAj F := hInput
      _ = complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j a hAj f :=
        complexFibreSmoothScalarRealCircleTraceAt_realPart
          C σ hSmooth j a hAj F
      _ = roundDiskTrace uA huA a := by
        change roundDiskTrace
          (complexFibreScalarRealDiskField C σ hSmooth
            (complexFibreSmoothScalarRealPart C σ hSmooth f) j a hAj)
          (complexFibreScalarRealDiskField_smooth C σ hSmooth
            (complexFibreSmoothScalarRealPart C σ hSmooth f) j a hAj) a = _
        rw [complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f hfReal]
      _ = boundaryTrace wA hwA hpA a := rfl
  have hNormalA : (((T v : E) : HC)) =
      -(longitudinalTrace wA hwA hpA a) := by
    calc
      _ = complexFibreSmoothExteriorScaledNormalAt
            C σ hSmooth j a hAj f := hOutput
      _ = -(longitudinalTrace wA hwA hpA a) :=
        complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal
          C σ hSmooth j a hAj f
  have hQ : complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j a hAj v =
      collarRobinRemainder wA hwA hpA a := by
    change (((T v : E) : HC) -
        absD (complexFibreActualExteriorRealDtNCoreToAbsD
          C σ hSmooth P A j a hAj v)) =
      -(longitudinalTrace wA hwA hpA a) -
        absD ⟨boundaryTrace wA hwA hpA a,
          boundaryTrace_mem_absDDomain wA hwA hpA a⟩
    rw [hNormalA]
    congr 1
    apply congrArg absD
    apply Subtype.ext
    exact hTraceA
  have hCut : collarRobinRemainder wA hwA hpA a =
      collarRobinRemainder wB hwB hpB a :=
    complexFibreRealHarmonicExterior_collarRemainder_cutoff_eq
      C σ hSmooth P A j a b hab.le hAj hBj fHarm
  have hZero : coeff (collarRobinRemainder wB hwB hpB a) 0 = 0 := by
    rw [← hCut, ← hQ]
    exact complexFibreActualExteriorDtNFourierDefect_mean_zero
      C σ hSmooth P A j a hAj v
  have hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi),
      laplace wB p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A f hfReal j a b hab.le hBj
        ((mem_complexFibreRealHarmonicExteriorSpace
          C σ hSmooth P A j a f).mp hfHarm).2
  have hMode (n : ℤ) (hn : n ≠ 0) :
      ‖coeff (collarRobinRemainder wB hwB hpB a) n‖ ≤
        (‖coeff (boundaryTrace wB hwB hpB a) n‖ +
         ‖coeff (boundaryTrace wB hwB hpB b) n‖) / (b - a) :=
    collarRobinRemainder_coeff_norm_le_twoBoundaryValues
      wB hwB hpB a b hab hharm n hn
  have hValue : ‖boundaryTrace wB hwB hpB b‖ ≤
      ‖boundaryTrace wB hwB hpB a‖ := by
    have h := complexFibreSmoothScalar_exterior_circle_norm_outer_le_inner
      C σ hSmooth P A f hfReal j a b hab.le hBj
        ((mem_complexFibreRealHarmonicExteriorSpace
          C σ hSmooth P A j a f).mp hfHarm).2
    change ‖boundaryTrace wB hwB hpB b‖ ≤
      ‖boundaryTrace wB hwB hpB a‖ at h
    exact h
  have hValCut : boundaryTrace wA hwA hpA a =
      boundaryTrace wB hwB hpB a := by
    have h := complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
      C σ hSmooth f j a b hab.le hAj hBj
    rw [complexFibreSmoothScalarRealPart_eq_self
      C σ hSmooth f hfReal] at h
    change roundDiskTrace uA huA a = roundDiskTrace uB huB a at h
    exact h
  have hBound := norm_le_two_of_twoCircle_coefficient_bound
    (collarRobinRemainder wB hwB hpB a)
    (boundaryTrace wB hwB hpB a)
    (boundaryTrace wB hwB hpB b)
    (b - a) (sub_pos.mpr hab) hZero hMode hValue
  calc
    ‖complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j a hAj v‖ =
        ‖collarRobinRemainder wB hwB hpB a‖ := by rw [hQ, hCut]
    _ ≤ (2 / (b - a)) * ‖boundaryTrace wB hwB hpB a‖ := hBound
    _ = (2 / (b - a)) * ‖(((v : E) : HC))‖ := by
      rw [← hValCut, ← hTraceA]

end ArithCoh.Archimedean
end
