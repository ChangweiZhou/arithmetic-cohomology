module

public import RequestProject.Archimedean.ComplexFibreUniformRealAreaAnchor
public import RequestProject.Archimedean.ComplexFibreSmoothRealTraceDifference
public import RequestProject.Archimedean.ComplexFibreSmoothScalarCircleTraceEnergyBound

set_option autoImplicit false

/-!
# Uniform graph-norm bound for a SINGLE original real circle trace

The completed two-radius trace-difference operator has no control over
constants. Here the gap is genuinely closed at the smooth level:
the previously proved radial-average anchor fixes the constant mode,
the original positive area density controls the annular value mass by
the actual scalar-area L² input, and the original global dbar energy
controls the annular gradient.

The result constructs a geometry-dependent operator bound uniform in
the smooth input, without a postulated trace theorem, mean-zero
condition, or supplied harmonic continuation operator.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance smoothRealSingleTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


/-- An original smooth real circle trace, not a trace difference.
The real-projection map is only REAL-linear as required. -/
def complexFibreSmoothScalarRealCircleTraceAt
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ]
      WentworthCircle.H :=
  (complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b).comp
    (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth)

/-- The actual original real smooth circle trace has a bound against
the full original scalar graph norm with a constant depending only on
the fixed geometry, the averaging radii, and the original density,
not on the datum f. In particular, the zero Fourier mode is included. -/
theorem exists_complexFibreSmoothScalarRealCircleTraceAt_graph_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a c b : ℝ) (hac : a < c) (hcb : c < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f‖ ≤
          M * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ := by
  obtain ⟨m, hm, hMassUniform⟩ :=
    exists_complexFibreUniformRealAnnulusAreaAnchor
      C σ hSmooth P A j b hBj
  let k : ℝ := Real.exp (2 * a) * (c - a)
  let α : ℝ := 2 * (2 * Real.pi)⁻¹
  let β : ℝ := α * (b - a)
  let valueCoeff : ℝ := α / (m * k)
  let ν : ℝ := 4 * β
  let Q : ℝ := max valueCoeff ν
  have hk : 0 < k := mul_pos (Real.exp_pos _) (sub_pos.mpr hac)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := mul_pos hα (sub_pos.mpr (hac.trans hcb))
  have hvalueCoeff : 0 ≤ valueCoeff := div_nonneg hα.le (mul_nonneg hm.le hk.le)
  have hν : 0 ≤ ν := mul_nonneg (by norm_num) hβ.le
  have hQ : 0 ≤ Q := hvalueCoeff.trans (le_max_left valueCoeff ν)
  refine ⟨Real.sqrt Q, Real.sqrt_nonneg _, ?_⟩
  intro f
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  let J : ℝ := ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2
  let D : ℝ := complexFibreScalarDbarEnergy C σ hSmooth P f
  let T : ℝ := ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f‖ ^ 2
  let V : ℝ := ∫ z in roundAnnulus a c, (u z) ^ 2
  let E : ℝ := ∫ z in roundAnnulus a b, energy u z
  have hV : m * V ≤ J := hMassUniform a c hcb.le f
  have hE : E ≤ 4 * D := by
    have hAnnulus := smooth_roundAnnulus_energy_le_roundDisk u hu a b
    have hDisk :=
      complexFibreSmoothScalar_realPart_roundDisk_energy_le
        C σ hSmooth P A f j b hBj
    exact hAnnulus.trans hDisk
  have hAnchor :
      k * T ≤ α * V + k * β * E := by
    have h :=
      roundDiskTrace_radial_mass_energy_anchor u hu a c b hac hcb
    change Real.exp (2 * a) * ((c - a) *
      ‖roundDiskTrace u hu b‖ ^ 2) ≤
      2 * (2 * Real.pi)⁻¹ *
        (∫ z in roundAnnulus a c, (u z) ^ 2) +
      Real.exp (2 * a) * ((c - a) *
        (2 * (2 * Real.pi)⁻¹ * ((b - a) *
          (∫ z in roundAnnulus a b, energy u z)))) at h
    change (Real.exp (2 * a) * (c - a)) * ‖roundDiskTrace u hu b‖ ^ 2 ≤
      (2 * (2 * Real.pi)⁻¹) * (∫ z in roundAnnulus a c, (u z) ^ 2) +
      (Real.exp (2 * a) * (c - a)) *
        ((2 * (2 * Real.pi)⁻¹) * (b - a)) *
          (∫ z in roundAnnulus a b, energy u z)
    convert h using 1 <;> ring
  have hVdiv : V ≤ m⁻¹ * J := by
    have h := (le_div_iff₀ hm).mpr (by nlinarith [hV] : V * m ≤ J)
    calc
      V ≤ J / m := h
      _ = m⁻¹ * J := by ring
  have hJ : 0 ≤ J := sq_nonneg _
  have hD : 0 ≤ D := by
    change 0 ≤ complexFibreScalarDbarEnergy C σ hSmooth P f
    rw [← complexFibreScalarSmoothFormDbar_norm_sq C σ hSmooth P f]
    exact sq_nonneg _
  have hScaled :
      T ≤ valueCoeff * J + ν * D := by
    have hUpper :
        k * T ≤ k * (valueCoeff * J + ν * D) := by
      calc
        k * T ≤ α * V + k * β * E := hAnchor
        _ ≤ α * (m⁻¹ * J) + k * β * (4 * D) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hVdiv hα.le)
            (mul_le_mul_of_nonneg_left hE (mul_nonneg hk.le hβ.le))
        _ = k * (valueCoeff * J + ν * D) := by
          dsimp [valueCoeff, ν]
          field_simp [hm.ne', hk.ne']
    exact (mul_le_mul_iff_of_pos_left hk).mp hUpper
  have hMax :
      valueCoeff * J + ν * D ≤ Q * (J + D) := by
    calc
      valueCoeff * J + ν * D ≤ Q * J + Q * D :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left valueCoeff ν) hJ)
          (mul_le_mul_of_nonneg_right (le_max_right valueCoeff ν) hD)
      _ = Q * (J + D) := by ring
  have hGraph :
      ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 =
        J + D :=
    complexFibreScalarSmoothGraphCore_norm_sq C σ hSmooth P A f
  have hSq :
      ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f‖ ^ 2 ≤
        Q * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 := by
    change T ≤ _
    rw [hGraph]
    exact hScaled.trans hMax
  have hR :
      (Real.sqrt Q *
        ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖) ^ 2 =
      Q * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ]
  rw [← hR] at hSq
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg Q) (norm_nonneg _))).mp hSq

end ArithCoh.Archimedean
end
