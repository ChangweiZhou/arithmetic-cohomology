module

public import RequestProject.Archimedean.ComplexFibreSmoothAnnulusRestrictedMass
public import RequestProject.Archimedean.ComplexFibreSmoothScalarCircleTraceEnergyBound
public import RequestProject.Archimedean.WentworthRoundDiskRadialAverageAnchor

set_option autoImplicit false

/-!
# True smooth circle trace controlled by a LOCAL open-annulus L² restriction

The input's original scalar-area L² norm is restricted to the annular
neighborhood in which an exterior cutoff is identically one, not to the
entire compact complex fibre or the enclosed disk. The energy term is
the actual global original dbar energy.

This controls all angular Fourier modes, including the constant mode;
m is derived from the original positive chart-area density and is
independent of f and of the shrinking inner averaging interval.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean
open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothAnnularTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The original geometric circle trace obeys an anchored inequality in
which the mass term is only the actual OPEN ANNULUS area-L² restriction.
The same positive weight m works for every original smooth f and
every s,c with a<s<c<b. -/
theorem exists_complexFibreSmoothRealAnnularTraceAnchor
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (s c : ℝ), a < s → s < c → c < b →
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        m * (Real.exp (2 * s) * (c - s)) *
          ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj f‖ ^ 2 ≤
        2 * (2 * Real.pi)⁻¹ *
          ‖LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ
            (complexFibreGlobalAreaMeasure C σ hSmooth O P A) 2
            (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)
            (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)‖ ^ 2 +
        m * (Real.exp (2 * s) * (c - s)) *
          (8 * (2 * Real.pi)⁻¹ * (b - s) *
            complexFibreScalarDbarEnergy C σ hSmooth P f) := by
  obtain ⟨m, hm, hMass⟩ :=
    exists_complexFibreSmoothRealAnnulusRestrictedMassBound
      C σ hSmooth P A j a b hBj
  refine ⟨m, hm, ?_⟩
  intro s c has hsc hcb f
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  let k : ℝ := Real.exp (2 * s) * (c - s)
  let α : ℝ := 2 * (2 * Real.pi)⁻¹
  let β : ℝ := α * (b - s)
  let V : ℝ := ∫ p in roundAnnulus s c, (u p) ^ 2
  let E : ℝ := ∫ p in roundAnnulus s b, energy u p
  let D : ℝ := complexFibreScalarDbarEnergy C σ hSmooth P f
  let L : ℝ := ‖LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A) 2
      (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)‖ ^ 2
  let T : ℝ := ‖complexFibreSmoothScalarRealCircleTraceAt
    C σ hSmooth j b hBj f‖ ^ 2
  have hV : m * V ≤ L := hMass s c has hcb f
  have hE : E ≤ 4 * D :=
    (smooth_roundAnnulus_energy_le_roundDisk u hu s b).trans
      (complexFibreSmoothScalar_realPart_roundDisk_energy_le
        C σ hSmooth P A f j b hBj)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hk : 0 ≤ k := mul_nonneg (Real.exp_pos _).le (sub_pos.mpr hsc).le
  have hβ : 0 ≤ β := mul_nonneg hα (sub_pos.mpr (hsc.trans hcb)).le
  have hAnchor : k * T ≤ α * V + k * β * E := by
    have h := roundDiskTrace_radial_mass_energy_anchor
      u hu s c b hsc hcb
    change Real.exp (2 * s) * ((c - s) *
      ‖roundDiskTrace u hu b‖ ^ 2) ≤
      2 * (2 * Real.pi)⁻¹ *
        (∫ p in roundAnnulus s c, (u p) ^ 2) +
      Real.exp (2 * s) * ((c - s) *
        (2 * (2 * Real.pi)⁻¹ * ((b - s) *
          (∫ p in roundAnnulus s b, energy u p)))) at h
    change k * T ≤ α * V + k * β * E
    convert h using 1 <;> ring
  have hBound :
      m * k * T ≤ α * L + m * k * (8 * (2 * Real.pi)⁻¹ * (b - s) * D) := by
    calc
      m * k * T ≤ m * (α * V + k * β * E) :=
        mul_le_mul_of_nonneg_left hAnchor hm.le
      _ = α * (m * V) + m * k * β * E := by ring
      _ ≤ α * L + m * k * β * (4 * D) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hV hα)
          (mul_le_mul_of_nonneg_left hE
            (mul_nonneg (mul_nonneg hm.le hk) hβ))
      _ = _ := by dsimp [α, β]; ring
  change m * (Real.exp (2 * s) * (c - s)) *
      ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f‖ ^ 2 ≤
      2 * (2 * Real.pi)⁻¹ *
        ‖LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ
          (complexFibreGlobalAreaMeasure C σ hSmooth O P A) 2
          (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)
          (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)‖ ^ 2 +
      m * (Real.exp (2 * s) * (c - s)) *
        (8 * (2 * Real.pi)⁻¹ * (b - s) *
          complexFibreScalarDbarEnergy C σ hSmooth P f)
  exact hBound

end ArithCoh.Archimedean
end
