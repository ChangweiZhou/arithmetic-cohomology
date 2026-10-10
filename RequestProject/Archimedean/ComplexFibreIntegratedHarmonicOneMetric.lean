module

public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOne
public import Mathlib.Analysis.Normed.Group.Quotient

/-! The existing weak H1 comparison preserves the actual quotient norm.
The quotient-to-orthogonal comparison is identified with orthogonal projection;
its norm follows from the quotient infimum and projection contractivity.
On harmonic adjoint graph vectors the graph norm equals the input L2 norm.
All maps are the previously constructed maps; no new regularity, comparison,
finite-dimensionality or metric-equivalence hypothesis is introduced. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHarmonicOneMetricPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "B" => LinearMap.range
  (ContinuousLinearMap.toLinearMap
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H))
local notation "Jstar" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H
local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "Q" => ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H
local notation "eO" => complexFibreIntegratedWeakL2H1EquivOrthogonal C σ hSmooth L P A H
local notation "eH" => complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H
local notation "hO" => complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth L P A H

local instance integratedHarmonicOneMetricRangeClosed : IsClosed (B : Set F) :=
  complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H

local instance integratedHarmonicOneMetricRangeComplete : CompleteSpace B :=
  (complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H).completeSpace_coe

/-- The inverse of the existing equivalence is the literal quotient class. -/
@[simp] theorem complexFibreIntegratedWeakL2H1EquivOrthogonal_symm_apply
    (η : Bᗮ) : (eO).symm η = (B).mkQ η.val := rfl

/-- The previously constructed quotient comparison takes a class to its
actual orthogonal projection, not an arbitrarily chosen representative. -/
@[simp] theorem complexFibreIntegratedWeakL2H1EquivOrthogonal_apply_mk
    (η : F) : eO ((B).mkQ η) = (Bᗮ).orthogonalProjection η := by
  apply (eO).symm.injective
  rw [(eO).symm_apply_apply,
    complexFibreIntegratedWeakL2H1EquivOrthogonal_symm_apply]
  apply (Submodule.Quotient.eq B).2
  change η - (Bᗮ).starProjection η ∈ B
  rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  exact (B).starProjection_apply_mem η

/-- Orthogonal projection realizes the infimum in the standard L2 quotient norm. -/
theorem complexFibreIntegratedWeakL2H1EquivOrthogonal_norm (q : Q) :
    ‖eO q‖ = ‖q‖ := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨η, hη, hηNorm⟩ := Submodule.Quotient.norm_mk_lt q hε
    calc
      ‖eO q‖ = ‖(Bᗮ).orthogonalProjection η‖ := by
        rw [← hη]
        change ‖eO ((B).mkQ η)‖ = ‖(Bᗮ).orthogonalProjection η‖
        rw [complexFibreIntegratedWeakL2H1EquivOrthogonal_apply_mk C σ hSmooth L P A H η]
      _ ≤ ‖η‖ := (Bᗮ).norm_orthogonalProjection_apply_le η
      _ ≤ ‖q‖ + ε := hηNorm.le
  · have hq : (B).mkQ (eO q : F) = q := (eO).symm_apply_apply q
    have hle := Submodule.Quotient.norm_mk_le B (eO q : F)
    change ‖(B).mkQ (eO q : F)‖ ≤ ‖(eO q : F)‖ at hle
    rw [hq] at hle
    exact hle

/-- Metric upgrade of the existing quotient-to-orthogonal linear equivalence. -/
def complexFibreIntegratedWeakL2H1IsometryOrthogonal : Q ≃ₗᵢ[ℂ] Bᗮ :=
  { eO with
    norm_map' := complexFibreIntegratedWeakL2H1EquivOrthogonal_norm C σ hSmooth L P A H }

/-- The harmonic graph has zero derivative, so its norm is its input L2 norm. -/
theorem complexFibreIntegratedHarmonicOneEquivOrthogonal_norm (g : Harm) :
    ‖hO g‖ = ‖g‖ := by
  have hs := complexFibreIntegratedAdjointGraph_norm_sq C σ hSmooth L P A H g.val
  have hg : Dstar g.val = 0 := g.property
  rw [hg, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hs
  change ‖Jstar g.val‖ = ‖g.val‖
  nlinarith [norm_nonneg (Jstar g.val), norm_nonneg g.val]

/-- Metric upgrade of the existing harmonic-graph input equivalence. -/
def complexFibreIntegratedHarmonicOneIsometryOrthogonal : Harm ≃ₗᵢ[ℂ] Bᗮ :=
  { hO with
    norm_map' := complexFibreIntegratedHarmonicOneEquivOrthogonal_norm C σ hSmooth L P A H }

/-- The existing weak quotient/harmonic map preserves the genuine standard quotient norm. -/
theorem complexFibreIntegratedWeakL2H1EquivHarmonicOne_norm (q : Q) :
    ‖eH q‖ = ‖q‖ := by
  have he : hO (eH q) = eO q := (hO).apply_symm_apply (eO q)
  calc
    ‖eH q‖ = ‖hO (eH q)‖ :=
      (complexFibreIntegratedHarmonicOneEquivOrthogonal_norm C σ hSmooth L P A H (eH q)).symm
    _ = ‖eO q‖ := congrArg norm he
    _ = ‖q‖ := complexFibreIntegratedWeakL2H1EquivOrthogonal_norm C σ hSmooth L P A H q

/-- The actual weak H1 quotient and actual harmonic graph are linearly isometric. -/
def complexFibreIntegratedWeakL2H1IsometryHarmonicOne : Q ≃ₗᵢ[ℂ] Harm :=
  { eH with
    norm_map' := complexFibreIntegratedWeakL2H1EquivHarmonicOne_norm C σ hSmooth L P A H }

/-- Forgetting the metric upgrade recovers exactly the original comparison. -/
@[simp] theorem complexFibreIntegratedWeakL2H1IsometryHarmonicOne_toLinearEquiv :
    (complexFibreIntegratedWeakL2H1IsometryHarmonicOne C σ hSmooth L P A H).toLinearEquiv =
      eH := rfl

/-- The isometry retains the original quotient class on its inverse. -/
@[simp] theorem complexFibreIntegratedWeakL2H1IsometryHarmonicOne_symm_apply
    (g : Harm) :
    (complexFibreIntegratedWeakL2H1IsometryHarmonicOne C σ hSmooth L P A H).symm g =
      (B).mkQ (Jstar g.val) := rfl

end ArithCoh.Archimedean
