module

public import RequestProject.Archimedean.ComplexFibreCompletedAnnularRealTraceAnchor

set_option autoImplicit false

/-!
# Actual completed real circle trace LOCALITY on an original open annulus

This is the genuine analytic trace-locality theorem needed to identify
the constrained Dirichlet minimizer's completed circle trace with its
smooth harmonic exterior realization. Its hypothesis says that the
ORIGINAL scalar-area L² input vanishes on a literal open original-chart
annulus. It does not demand vanishing on the enclosed disk or outside
the annulus.

The proof uses a uniform local mass anchor and takes the averaging
radii to the trace circle from within the annulus. Therefore the
result does not assume a boundary circle has zero area measure.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance annularRealTraceLocalityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance annularRealTraceLocalityNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Vanishing of the ORIGINAL completed scalar input on a genuine open
annulus (a,b) forces the REAL circle trace at its OUTER boundary b
to be zero. No disk-vanishing premise is imposed. -/
theorem complexFibreIntegratedRealTrace_zero_of_openAnnulusRestriction_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hg : complexFibreScalarOpenAnnulusRestriction
      C σ hSmooth P A j a b g = 0) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj g = 0 := by
  obtain ⟨m, hm, hAnchor⟩ :=
    exists_complexFibreCompletedAnnularRealTraceAnchor
      C σ hSmooth P A j a b hab hBj
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj
  let D := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  let v : ℝ := ‖T g‖ ^ 2
  let rate : ℝ → ℝ := fun s =>
    8 * (2 * Real.pi)⁻¹ * (b - s) * ‖D g‖ ^ 2
  have hRate : Tendsto rate (𝓝[<] b) (𝓝 0) := by
    have hc : Continuous rate := by
      dsimp [rate]
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa [rate] using ht
  have hInside : ∀ᶠ s : ℝ in 𝓝[<] b, a < s :=
    (Ioi_mem_nhds hab).filter_mono nhdsWithin_le_nhds
  have hUpper : ∀ᶠ s : ℝ in 𝓝[<] b, v ≤ rate s := by
    filter_upwards [self_mem_nhdsWithin, hInside] with s hsb has
    let c : ℝ := (s + b) / 2
    have hsc : s < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have h := hAnchor s c has hsc hcb g
    let k : ℝ := m * (Real.exp (2 * s) * (c - s))
    have hk : 0 < k :=
      mul_pos hm (mul_pos (Real.exp_pos _) (sub_pos.mpr hsc))
    have hK :
        k * ‖T g‖ ^ 2 ≤
          k * (8 * (2 * Real.pi)⁻¹ * (b - s) * ‖D g‖ ^ 2) := by
      simpa only [k, T, D, hg, norm_zero, zero_pow, mul_zero, zero_add,
        mul_assoc] using h
    change ‖T g‖ ^ 2 ≤
      8 * (2 * Real.pi)⁻¹ * (b - s) * ‖D g‖ ^ 2
    exact (mul_le_mul_iff_of_pos_left hk).mp hK
  have hv : v ≤ 0 := ge_of_tendsto hRate hUpper
  have hn : ‖T g‖ = 0 := by
    dsimp [v] at hv
    nlinarith [norm_nonneg (T g)]
  exact norm_eq_zero.mp hn

/-- True LOCALITY: two original completed Hilbert graph elements
with equal scalar-area L² inputs on an open annulus have IDENTICAL
completed real Haar-L² traces at that annulus's outer boundary.
This is equality of the independently constructed geometric traces,
not a model-space axiom or a supplied agreement operator. -/
theorem complexFibreIntegratedRealTrace_eq_of_openAnnulusInput_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g h : G)
    (heq : complexFibreScalarOpenAnnulusRestriction
      C σ hSmooth P A j a b g =
      complexFibreScalarOpenAnnulusRestriction
        C σ hSmooth P A j a b h) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj g =
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj h := by
  have hzero :
      complexFibreScalarOpenAnnulusRestriction
        C σ hSmooth P A j a b (g - h) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact heq
  have htrace :=
    complexFibreIntegratedRealTrace_zero_of_openAnnulusRestriction_zero
      C σ hSmooth P A j a b hab hBj (g - h) hzero
  rw [map_sub, sub_eq_zero] at htrace
  exact htrace

end ArithCoh.Archimedean
end
