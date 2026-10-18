module

public import RequestProject.Archimedean.ComplexFibreBergmanPartitionIndependence
public import RequestProject.Archimedean.ComplexFibreHolomorphicOneFormFinite

/-!
# The actual canonical nonnegative Bergman density

The partition and finite-dimensionality instance are constructed. The density
has no supplied partition, area, metric, pairing, orthonormal basis, or finite
premise. Positive finrank remains explicit only for total-mass normalization.
No claim of strict pointwise positivity or no-common-zero theorem is made.

Source-only candidate pending the exact donor, adapter, and serial proof gate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "P₀" => complexFibreCanonicalUnitPartition C σ hSmooth

local instance canonicalBergmanPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The actual normalized nonnegative Bergman coefficient. All auxiliary
analytic choices are constructed and proved immaterial. -/
def complexFibreCanonicalBergmanDensity (i : I) (z : ℂ) : ℝ :=
  complexFibreNonnegativeBergmanDensity C σ hSmooth P₀ i z

theorem complexFibreCanonicalBergmanDensity_eq_partition
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O) (i : I) (z : ℂ) :
    complexFibreCanonicalBergmanDensity C σ hSmooth i z =
      complexFibreNonnegativeBergmanDensity C σ hSmooth P i z :=
  complexFibreNonnegativeBergmanDensity_partition_independent C σ hSmooth P₀ P i z

theorem complexFibreCanonicalBergmanDensity_eq_basis
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P))
    (i : I) (z : ℂ) :
    complexFibreCanonicalBergmanDensity C σ hSmooth i z =
      complexFibreBergmanDensityOfBasis C σ hSmooth P b i z := by
  rw [complexFibreCanonicalBergmanDensity_eq_partition C σ hSmooth P]
  exact complexFibreNonnegativeBergmanDensity_eq_basis C σ hSmooth P b i z

theorem complexFibreCanonicalBergmanDensity_nonneg (i : I) (z : ℂ) :
    0 ≤ complexFibreCanonicalBergmanDensity C σ hSmooth i z :=
  complexFibreNonnegativeBergmanDensity_nonneg C σ hSmooth P₀ i z

/-- Strict positivity at a point is exactly nonvanishing of some genuine
holomorphic differential there; no global base-point-freeness is assumed. -/
theorem complexFibreCanonicalBergmanDensity_pos_iff
    (hpos : 0 < Module.finrank ℂ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth))
    (i : I) (z : ℂ) :
    0 < complexFibreCanonicalBergmanDensity C σ hSmooth i z ↔
      ∃ form : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth, form.val i z ≠ 0 := by
  have hP : 0 < Module.finrank ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P₀) := by
    rw [← (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P₀).finrank_eq]
    exact hpos
  exact complexFibreBergmanDensityOfBasis_pos_iff C σ hSmooth P₀
    (stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P₀)) hP i z

theorem complexFibreCanonicalBergmanDensity_zero_outside
    (i : I) (z : ℂ) (hz : z ∉ (φ i).target) :
    complexFibreCanonicalBergmanDensity C σ hSmooth i z = 0 :=
  complexFibreBergmanDensityOfBasis_zero_outside C σ hSmooth P₀
    (stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P₀)) i z hz

theorem complexFibreCanonicalBergmanDensity_smooth (i : I) :
    ContDiffOn ℝ ∞ (complexFibreCanonicalBergmanDensity C σ hSmooth i) (φ i).target :=
  complexFibreNonnegativeBergmanDensity_smooth C σ hSmooth P₀ i

theorem complexFibreCanonicalBergmanDensity_transition
    (i j : I) {z : ℂ} (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    complexFibreCanonicalBergmanDensity C σ hSmooth i z =
      Complex.normSq (deriv ((φ i).symm.trans (φ j)) z) *
        complexFibreCanonicalBergmanDensity C σ hSmooth j (((φ i).symm.trans (φ j)) z) :=
  complexFibreNonnegativeBergmanDensity_transition C σ hSmooth P₀ i j hz

theorem complexFibreCanonicalBergmanDensity_supported_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O) (i : P.frames) :
    Integrable (fun z : ℂ => complexFibrePartitionChartWeight C σ hSmooth O P i z *
      complexFibreCanonicalBergmanDensity C σ hSmooth i.val z) := by
  simp_rw [complexFibreCanonicalBergmanDensity_eq_partition C σ hSmooth P]
  exact complexFibreBergmanDensityOfBasis_supported_integrable C σ hSmooth P
    (stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)) i

/-- Every actual subordinate partition integrates the same constructed
canonical density to one when the holomorphic-form rank is positive. -/
theorem complexFibreCanonicalBergmanDensity_integral_one
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (hpos : 0 < Module.finrank ℂ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreCanonicalBergmanDensity C σ hSmooth i.val z) = 1 := by
  have hP : 0 < Module.finrank ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) := by
    rw [← (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P).finrank_eq]
    exact hpos
  simp_rw [complexFibreCanonicalBergmanDensity_eq_partition C σ hSmooth P]
  exact complexFibreNonnegativeBergmanDensity_integral_one C σ hSmooth P hP

end ArithCoh.Archimedean
