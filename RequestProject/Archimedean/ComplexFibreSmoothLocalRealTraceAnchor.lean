module

public import RequestProject.Archimedean.ComplexFibreUniformLocalRealMass
public import RequestProject.Archimedean.ComplexFibreSmoothRealSingleTraceAnchor

set_option autoImplicit false

/-!
# Locally anchored estimate for the original geometric smooth real trace

The LOCAL restricted area mass appears, not the full global L² mass.
This is the genuinely useful form for an original disk-vanishing
Dirichlet variation. The second term is (SheafOfModules.unit C.X.ringCatSheaf)(b-a) times the actual global
dbar energy. In the eventual completed-graph argument, shrinking an
interior annulus while using local L² convergence should force the
boundary trace of a disk-vanishing variation to zero.

The original area-weight lower bound m is geometric and works for
EVERY smooth datum and every averaging interval in that disk.
No local L²/graph comparison or trace locality is assumed.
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
local instance smoothLocalRealAnchorTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


/-- This is the real, LOCAL, original-geometry collar trace inequality.
The area contribution is supported inside the SAME disk of radius exp b
whose boundary trace is being evaluated; its geometry-dependent
strictly positive multiplier m is chosen before f and a,c. -/
theorem exists_complexFibreSmoothLocalRealTraceAnchor
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (a c : ℝ), a < c → c < b →
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        m * (Real.exp (2 * a) * (c - a)) *
          ‖complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj f‖ ^ 2 ≤
          2 * (2 * Real.pi)⁻¹ *
            (∫ p in
              (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ''
                Metric.closedBall (0 : ℂ) (Real.exp b),
              (f.val p).re ^ 2
                ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) +
          m * (Real.exp (2 * a) * (c - a)) *
            (8 * (2 * Real.pi)⁻¹ * (b - a) *
              complexFibreScalarDbarEnergy C σ hSmooth P f) := by
  obtain ⟨m, hm, hMassUniform⟩ :=
    exists_complexFibreUniformLocalRealAnnulusMass
      C σ hSmooth P A j b hBj
  refine ⟨m, hm, ?_⟩
  intro a c hac hcb f
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  let L : ℝ := ∫ p in
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b),
      (f.val p).re ^ 2
        ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
  let V : ℝ := ∫ z in roundAnnulus a c, (u z) ^ 2
  let E : ℝ := ∫ z in roundAnnulus a b, energy u z
  let D : ℝ := complexFibreScalarDbarEnergy C σ hSmooth P f
  let T : ℝ := ‖complexFibreSmoothScalarRealCircleTraceAt
    C σ hSmooth j b hBj f‖ ^ 2
  let k : ℝ := Real.exp (2 * a) * (c - a)
  let α : ℝ := 2 * (2 * Real.pi)⁻¹
  let β : ℝ := α * (b - a)
  have hV : m * V ≤ L := hMassUniform a c hcb.le f
  have hE : E ≤ 4 * D := by
    have hAnnulus := smooth_roundAnnulus_energy_le_roundDisk u hu a b
    have hDisk := complexFibreSmoothScalar_realPart_roundDisk_energy_le
      C σ hSmooth P A f j b hBj
    exact hAnnulus.trans hDisk
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hk : 0 ≤ k :=
    mul_nonneg (Real.exp_pos _).le (sub_pos.mpr hac).le
  have hβ : 0 ≤ β := mul_nonneg hα (sub_pos.mpr (hac.trans hcb)).le
  have hAnchor : k * T ≤ α * V + k * β * E := by
    have h := roundDiskTrace_radial_mass_energy_anchor
      u hu a c b hac hcb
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
  have hScaled := mul_le_mul_of_nonneg_left hAnchor hm.le
  have hRight :
      m * (k * T) ≤ α * L + (m * k * β) * (4 * D) := by
    calc
      m * (k * T) ≤ m * (α * V + k * β * E) := hScaled
      _ = α * (m * V) + (m * k * β) * E := by ring
      _ ≤ α * L + (m * k * β) * (4 * D) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hV hα)
          (mul_le_mul_of_nonneg_left hE
            (mul_nonneg (mul_nonneg hm.le hk) hβ))
  change m * k * T ≤ α * L + m * k *
    (8 * (2 * Real.pi)⁻¹ * (b - a) * D)
  convert hRight using 1 <;> dsimp [α, β] <;> ring

end ArithCoh.Archimedean
end
