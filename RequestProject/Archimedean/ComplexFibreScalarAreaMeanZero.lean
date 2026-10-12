module

public import RequestProject.Archimedean.ComplexFibreScalarPositiveKernel
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Actual scalar area integral and the literal mean-zero Hilbert subspace

The area integral is the inner product against the genuine constant-one L2
class, hence a bounded complex-linear map. Orthogonality to all actual
constants is precisely zero integral. Under explicit preconnectedness the
proved kernel theorem gives the same statement for the actual positive
operator. No division by total area, nonempty carrier, or positive-volume
assumption is needed for this zero-integral normalization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set InnerProductSpace
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance complexFibreScalarAreaMeanZeroPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarAreaMeanZeroPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarAreaMeanZeroPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => Lp ℂ 2 μ
local notation "const" => complexFibreScalarAreaL2Constants C σ hSmooth P A

/-- The original finite area measure makes every full scalar L2 class integrable. -/
theorem complexFibreScalarAreaL2_integrable (f : E) : Integrable f μ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  exact (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)

/-- The actual constant class pairs with a scalar by its literal area integral. -/
theorem complexFibreScalarAreaL2Constants_inner (c : ℂ) (f : E) :
    ⟪const c, f⟫_ℂ = star c * ∫ p, f p ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [complexFibreScalarAreaL2Constants_ae C σ hSmooth P A c] with p hp
  rw [RCLike.inner_apply', hp]
  rfl

/-- The genuine area integral, as an actual bounded complex-linear functional. -/
def complexFibreScalarAreaIntegral : E →L[ℂ] ℂ :=
  innerSL ℂ (const 1)

theorem complexFibreScalarAreaIntegral_apply (f : E) :
    complexFibreScalarAreaIntegral C σ hSmooth P A f = ∫ p, f p ∂μ := by
  change ⟪const 1, f⟫_ℂ = _
  rw [complexFibreScalarAreaL2Constants_inner, star_one, one_mul]

/-- The literal integral-zero subspace in the full original scalar area L2. -/
def complexFibreScalarAreaMeanZero : Submodule ℂ E :=
  (complexFibreScalarAreaIntegral C σ hSmooth P A).ker

theorem complexFibreScalarAreaMeanZero_mem (f : E) :
    f ∈ complexFibreScalarAreaMeanZero C σ hSmooth P A ↔ ∫ p, f p ∂μ = 0 := by
  change complexFibreScalarAreaIntegral C σ hSmooth P A f = 0 ↔ _
  rw [complexFibreScalarAreaIntegral_apply]

theorem complexFibreScalarAreaMeanZero_isClosed :
    IsClosed (complexFibreScalarAreaMeanZero C σ hSmooth P A : Set E) :=
  (complexFibreScalarAreaIntegral C σ hSmooth P A).isClosed_ker

/-- Orthogonality to the literal constant-function range is exactly zero integral,
including the degenerate zero-measure case. -/
theorem complexFibreScalarConstants_orthogonal_iff_integral_zero (f : E) :
    f ∈ (LinearMap.range const)ᗮ ↔ ∫ p, f p ∂μ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := h (const 1) (LinearMap.mem_range_self const 1)
    simpa only [complexFibreScalarAreaL2Constants_inner, star_one, one_mul] using h1
  · intro hf g hg
    obtain ⟨c, rfl⟩ := hg
    rw [complexFibreScalarAreaL2Constants_inner, hf, mul_zero]

/-- The actual positive-kernel complement is the literal integral-zero space,
using the proved kernel characterization and explicit preconnectedness. -/
theorem complexFibreScalarPositiveKernel_orthogonal_eq_meanZero
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) :
    (complexFibreScalarPositiveKernel C σ hSmooth P A)ᗮ =
      complexFibreScalarAreaMeanZero C σ hSmooth P A := by
  rw [complexFibreScalarPositiveKernel_eq_constants C σ hSmooth P A hConnected]
  ext f
  exact (complexFibreScalarConstants_orthogonal_iff_integral_zero C σ hSmooth P A f).trans
    (complexFibreScalarAreaMeanZero_mem C σ hSmooth P A f).symm

end ArithCoh.Archimedean
