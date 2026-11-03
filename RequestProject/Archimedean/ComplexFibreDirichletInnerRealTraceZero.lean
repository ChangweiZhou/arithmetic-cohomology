module

public import RequestProject.Archimedean.ComplexFibreIntegratedLocalRealTraceAnchor

set_option autoImplicit false

/-!
# Vanishing of the ACTUAL completed real boundary trace inside a Dirichlet disk

The original completed Dirichlet constraint means that the original
scalar-area L² input vanishes on the original OPEN coordinate disk.
The newly proved completed local real trace estimate bounds a smaller
closed-disk circle trace by the original restriction norm plus a radial
energy term. The restriction norm is zero for an actual variation;
shrinking the radial averaging interval forces the boundary trace to
zero.

No boundary-nullity axiom, no abstract harmonic trace, and no
hypothetical smooth core of disk-vanishing functions is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance innerRealTraceZeroTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance innerRealTraceZeroGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Genuine completed circle trace vanishes at EVERY strictly inner
radius of the original disk if the completed scalar-area input
vanishes on the original OPEN Dirichlet disk. This proves locality
for an actual submodule of the completed global Dolbeault graph,
not for a separate test-field completion.

The closed inner disk is strictly included in the open constrained
disk. The proof does not compare the mass of the boundary circle. -/
theorem complexFibreScalarDirichletVariation_innerRealTrace_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hba : b < a)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hg : g ∈ complexFibreScalarDirichletVariations
      C σ hSmooth P A j a) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj g = 0 := by
  obtain ⟨m, hm, hAnchor⟩ :=
    exists_complexFibreIntegratedLocalRealTraceAnchor
      C σ hSmooth P A j b a hba hBj
  have hDisk :
      complexFibreScalarDiskRestriction C σ hSmooth P A j a g = 0 := by
    exact hg
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj
  let D := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  let v : ℝ := ‖T g‖ ^ 2
  let rate : ℝ → ℝ := fun s =>
    8 * (2 * Real.pi)⁻¹ * (b - s) * ‖D g‖ ^ 2
  have hRate :
      Tendsto rate (𝓝[<] b) (𝓝 0) := by
    have hc : Continuous rate := by
      dsimp only [rate]
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa [rate] using ht
  have hUpper : ∀ᶠ s : ℝ in 𝓝[<] b, v ≤ rate s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsb : s < b := hs
    let t : ℝ := (s + b) / 2
    have hst : s < t := by
      dsimp [t]
      linarith
    have htb : t < b := by
      dsimp [t]
      linarith
    have h := hAnchor s t hst htb g
    let k : ℝ := m * (Real.exp (2 * s) * (t - s))
    have hk : 0 < k :=
      mul_pos hm (mul_pos (Real.exp_pos _) (sub_pos.mpr hst))
    have hK :
        k * ‖T g‖ ^ 2 ≤
          k * (8 * (2 * Real.pi)⁻¹ * (b - s) * ‖D g‖ ^ 2) := by
      simpa [k, T, D, hDisk, mul_assoc] using h
    change ‖T g‖ ^ 2 ≤
      8 * (2 * Real.pi)⁻¹ * (b - s) * ‖D g‖ ^ 2
    exact (mul_le_mul_iff_of_pos_left hk).mp hK
  have hv : v ≤ 0 := ge_of_tendsto hRate hUpper
  have hnorm : ‖T g‖ = 0 := by
    dsimp [v] at hv
    nlinarith [norm_nonneg (T g)]
  exact norm_eq_zero.mp hnorm

end ArithCoh.Archimedean
end
