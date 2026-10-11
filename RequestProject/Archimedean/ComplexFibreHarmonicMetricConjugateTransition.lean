module

public import RequestProject.Archimedean.ComplexFibreFormL2OverlapCompatibility
public import RequestProject.Archimedean.ComplexFibreHarmonicMetricConjugateGluing

/-!
# Complementary transitions of actual harmonic analytic coefficients

The completed one-form overlap law is divided only where both original
partition weights are positive. Metric conjugation then gives the inverse
line-frame multiplier and holomorphic chart derivative. The chosen analytic
representatives satisfy this law pointwise, by geometric a.e. pullback and
full support of complex Lebesgue measure.

The charts and frame multipliers are the original ones. No canonical-bundle
identification or perfect Serre pairing is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicMetricConjugateTransitionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The actual common domain on which both completed partition coordinates
can be normalized. -/
def complexFibrePartitionPositiveOverlap
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames) : Set ℂ :=
  (complexFibrePartitionPositiveTarget C σ hSmooth L P i : Set ℂ) ∩
    (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source ∩
      ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) ⁻¹'
        (complexFibrePartitionPositiveTarget C σ hSmooth L P j : Set ℂ))

theorem complexFibrePartitionPositiveOverlap_isOpen
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames) :
    IsOpen (complexFibrePartitionPositiveOverlap C σ hSmooth L P i j) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  exact (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen.inter
    (T.continuousOn.isOpen_inter_preimage T.open_source
      (complexFibrePartitionPositiveTarget C σ hSmooth L P j).isOpen)

private theorem normalizedMetricConjugate_covariance
    (g r d qi qj : ℂ) (wi wj hi hj : ℝ)
    (hwi : wi ≠ 0) (hwj : wj ≠ 0)
    (hgr : g * r = 1) (hh : hi = Complex.normSq r * hj)
    (hq : (wj : ℂ) * qi = (wi : ℂ) * (g * star d * qj)) :
    (hi : ℂ) * conj qi / (wi : ℂ) =
      g⁻¹ * ((hj : ℂ) * conj qj / (wj : ℂ)) * d := by
  have hqbar := congrArg conj hq
  simp only [map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj] at hqbar
  have hrr : conj r * conj g = 1 := by
    simpa only [map_mul, map_one, mul_comm] using congrArg conj hgr
  have hinv : g⁻¹ = r := inv_eq_of_mul_eq_one_right hgr
  have hcross : ((hi : ℂ) * conj qi) * (wj : ℂ) =
      (g⁻¹ * ((hj : ℂ) * conj qj) * d) * (wi : ℂ) := by
    rw [hh, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, hinv]
    calc
      _ = (conj r * r * (hj : ℂ)) * ((wj : ℂ) * conj qi) := by ring
      _ = (conj r * r * (hj : ℂ)) *
          ((wi : ℂ) * (conj g * d * conj qj)) := by rw [hqbar]
      _ = (conj r * conj g) *
          ((r * ((hj : ℂ) * conj qj) * d) * (wi : ℂ)) := by ring
      _ = _ := by rw [hrr, one_mul]
  calc
    _ = (g⁻¹ * ((hj : ℂ) * conj qj) * d) / (wj : ℂ) :=
      (div_eq_div_iff (Complex.ofReal_ne_zero.mpr hwi)
        (Complex.ofReal_ne_zero.mpr hwj)).mpr hcross
    _ = _ := by ring

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The actual normalized completed coefficients obey the complementary
transition almost everywhere on the positive overlap. -/
theorem complexFibreIntegratedHarmonicOne_normalizedMetricConjugate_transition_ae
    (h : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict (complexFibrePartitionPositiveOverlap C σ hSmooth L P i j),
      complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H h i z =
        (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z)⁻¹ *
          complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H h j
            (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j.val)) z) *
          deriv ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ i.val).symm.trans (φ j.val)
  let η := complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H h.val
  let s := complexFibrePartitionPositiveOverlap C σ hSmooth L P i j
  have hs : IsOpen s := complexFibrePartitionPositiveOverlap_isOpen C σ hSmooth L P i j
  have hsub : s ⊆ T.source := fun _ hz => hz.2.1
  have hov := ae_restrict_of_ae_restrict_of_subset hsub
    (complexFibreFormL2FiniteCoordinates_weighted_overlap C σ hSmooth L P H η i j)
  filter_upwards [hov, ae_restrict_mem hs.measurableSet] with z hq hz
  have hwi : complexFibrePartitionChartWeight C σ hSmooth L P i z =
      P.weight i ((φ i.val).symm z) :=
    complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1.1
  have hwj : complexFibrePartitionChartWeight C σ hSmooth L P j (T z) =
      P.weight j ((φ i.val).symm z) := by
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P j hz.2.2.1]
    exact congrArg (P.weight j) ((φ j.val).left_inv hz.2.1.2)
  have hwi0 : P.weight i ((φ i.val).symm z) ≠ 0 := hz.1.2.ne'
  have hwj0 : P.weight j ((φ i.val).symm z) ≠ 0 := by
    rw [← hwj, complexFibrePartitionChartWeight_apply C σ hSmooth L P j hz.2.2.1]
    exact hz.2.2.2.ne'
  have hq' :
      (P.weight j ((φ i.val).symm z) : ℂ) *
        complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z =
      (P.weight i ((φ i.val).symm z) : ℂ) *
        (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z * star (deriv T z) *
          complexFibreFormL2CoordinateProjection C σ hSmooth L P H j η (T z)) := by
    simpa only [complexFibreFormFrameCoefficient,
      complexFibreFormL2CoordinateProjection_apply] using hq
  unfold complexFibreIntegratedHarmonicOne_normalizedMetricConjugate
  rw [hwi, hwj]
  exact normalizedMetricConjugate_covariance _ _ _ _ _ _ _ _ _
    hwi0 hwj0
    (complexFibreLineFrameCoefficient_mul_reverse_transport
      C σ hSmooth L i.val j.val z hz.2.1)
    (H.transition i.val j.val z hz.2.1) hq'

/-- The glued analytic representatives satisfy the genuine complementary
chart law pointwise. The null-set pullback and full-support argument are
proved for the actual chart transition. -/
theorem complexFibreIntegratedHarmonicOne_analyticMetricConjugate_transition
    (h : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) (i j : P.frames)
    {z : ℂ} (hz : z ∈ complexFibrePartitionPositiveOverlap C σ hSmooth L P i j) :
    complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H h i z =
      (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z)⁻¹ *
        complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H h j
          (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z) *
        deriv ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) z := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let s := complexFibrePartitionPositiveOverlap C σ hSmooth L P i j
  let F := complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H h
  have hs : IsOpen s := complexFibrePartitionPositiveOverlap_isOpen C σ hSmooth L P i j
  have hsub : s ⊆ T.source := fun _ hw => hw.2.1
  have hsubi : s ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i := fun _ hw => hw.1
  have hmap : MapsTo T s (complexFibrePartitionPositiveTarget C σ hSmooth L P j) :=
    fun _ hw => hw.2.2
  have hei := ae_restrict_of_ae_restrict_of_subset hsubi
    (complexFibreIntegratedHarmonicOne_analyticMetricConjugate_ae_eq C σ hSmooth L P A H h i)
  have hej := complexFibreFrameTransition_ae_pullback_mapsTo C σ hSmooth L i.val j.val
    hs.measurableSet hsub hmap
    (complexFibreIntegratedHarmonicOne_analyticMetricConjugate_ae_eq C σ hSmooth L P A H h j)
  have hae : F i =ᵐ[volume.restrict s] fun w =>
      (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val w)⁻¹ *
        F j (T w) * deriv T w := by
    filter_upwards [hei, hej,
      complexFibreIntegratedHarmonicOne_normalizedMetricConjugate_transition_ae
        C σ hSmooth L P A H h i j] with w hi hj hw
    change F i w = _ at hi
    change F j (T w) = _ at hj
    rw [hi, hj]
    exact hw
  have hci : ContinuousOn (F i) s :=
    (complexFibreIntegratedHarmonicOne_analyticMetricConjugate_analyticOnNhd
      C σ hSmooth L P A H h i).continuousOn.mono hsubi
  have hcj : ContinuousOn (fun w => F j (T w)) s :=
    (complexFibreIntegratedHarmonicOne_analyticMetricConjugate_analyticOnNhd
      C σ hSmooth L P A H h j).continuousOn.comp (T.continuousOn.mono hsub) hmap
  have hcg : ContinuousOn
      (fun w => (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val w)⁻¹) s :=
    ((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i.val j.val).continuousOn.inv₀
      (fun w hw => complexFibreLineFrameCoefficient_ne_zero
        C σ hSmooth L i.val j.val w hw)).mono hsub
  have hcd : ContinuousOn (deriv T) s :=
    (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val).deriv.continuousOn.mono hsub
  exact Measure.eqOn_open_of_ae_eq hae hs hci ((hcg.mul hcj).mul hcd) hz

end ArithCoh.Archimedean

