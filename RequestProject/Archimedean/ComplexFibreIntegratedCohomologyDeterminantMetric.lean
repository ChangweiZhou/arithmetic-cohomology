module

public import RequestProject.Archimedean.ComplexFibreIntegratedCohomologyDeterminant
public import RequestProject.FiniteHermitian.CoordinateMetric

public import Lean.LibrarySuggestions.Basic

-- Lean 4.28 suggestion-index export times out in this module.
-- Exclude these explicit theorem names only from retrieval metadata;
-- statements, proofs, and kernel checking remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminant_norm_eq"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminant_inner"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantCoordinateIsometry_toLinearEquiv"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedHarmonicDeterminant_norm_eq"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedHarmonicDeterminant_inner"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantIsometryHarmonic_toLinearEquiv"


/-! Bundle the accepted explicit determinant norm on its original exterior
tensor/dual carrier. The inner product uses the same actual coordinate
equivalence, so its norm is the already proved basis-independent norm.
The harmonic map is the accepted determinant map, now bundled using its
proved norm equality. No analytic normalization or geometric comparison
is introduced here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian
open scoped InnerProductSpace TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDeterminantMetricPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "DetHarm" => ComplexFibreIntegratedHarmonicDeterminantLine C σ hSmooth L P A H
local notation "coord" => complexFibreIntegratedCohomologyDeterminantCoordinate C σ hSmooth L P A H
local notation "N" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "NH" => complexFibreIntegratedHarmonicDeterminantNorm C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedCohomologyDeterminantEquivHarmonic C σ hSmooth L P A H

/- Cache the inherited tensor-product structures before either normed-group
instance is registered. This avoids speculative typeclass unification between
the large cohomology and harmonic determinant carriers. -/
local instance integratedDeterminantMetricCohomologyAddCommGroup : AddCommGroup DetH :=
  TensorProduct.addCommGroup

local instance integratedDeterminantMetricHarmonicAddCommGroup : AddCommGroup DetHarm :=
  TensorProduct.addCommGroup

local instance integratedDeterminantMetricCohomologyModule : Module ℂ DetH :=
  TensorProduct.leftModule

local instance integratedDeterminantMetricHarmonicModule : Module ℂ DetHarm :=
  TensorProduct.leftModule

/-- The genuine exterior determinant carrier receives its accepted norm. -/
instance complexFibreIntegratedCohomologyDeterminantNormedAddCommGroup :
    NormedAddCommGroup DetH :=
  complexCoordinateNormedAddCommGroup (V := DetH) coord

instance complexFibreIntegratedCohomologyDeterminantInnerProductSpace :
    InnerProductSpace ℂ DetH :=
  complexCoordinateInnerProductSpace (V := DetH) coord

/-- The bundled norm is exactly the accepted basis-independent explicit norm. -/
@[simp] theorem complexFibreIntegratedCohomologyDeterminant_norm_eq (t : DetH) :
    ‖t‖ = N t := rfl

theorem complexFibreIntegratedCohomologyDeterminant_inner (t u : DetH) :
    ⟪t, u⟫_ℂ = ⟪coord t, coord u⟫_ℂ := rfl

/-- The existing coordinate isometry does not replace the exterior carrier. -/
def complexFibreIntegratedCohomologyDeterminantCoordinateIsometry : DetH ≃ₗᵢ[ℂ] ℂ :=
  { coord with norm_map' := fun _ => rfl }

@[simp] theorem complexFibreIntegratedCohomologyDeterminantCoordinateIsometry_toLinearEquiv :
    (complexFibreIntegratedCohomologyDeterminantCoordinateIsometry C σ hSmooth L P A H).toLinearEquiv =
      coord := rfl

instance complexFibreIntegratedCohomologyDeterminantFiniteDimensional :
    FiniteDimensional ℂ DetH := (coord).symm.finiteDimensional

local notation "Harm0" => complexFibreIntegratedHarmonicKernel C σ hSmooth L P A H
local notation "Harm1" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "hb0" => complexFibreIntegratedHarmonicZeroOrthonormalBasis C σ hSmooth L P A H
local notation "hb1" => complexFibreIntegratedHarmonicOneOrthonormalBasis C σ hSmooth L P A H

/- Use the accepted producer's exact inherited harmonic structures. -/
local instance integratedDeterminantMetricHarmonicZeroModule : Module ℂ Harm0 :=
  integratedCohomologyDeterminantHarmonicZeroModule C σ hSmooth L P A H

local instance integratedDeterminantMetricHarmonicOneModule : Module ℂ Harm1 :=
  integratedCohomologyDeterminantHarmonicOneModule C σ hSmooth L P A H

local instance integratedDeterminantMetricHarmonicOneSMul : SMul ℂ Harm1 :=
  integratedCohomologyDeterminantHarmonicOneSMul C σ hSmooth L P A H

local instance integratedDeterminantMetricHarmonicZeroInnerProductSpace :
    InnerProductSpace ℂ Harm0 :=
  integratedCohomologyDeterminantHarmonicZeroInnerProductSpace C σ hSmooth L P A H

local instance integratedDeterminantMetricHarmonicOneInnerProductSpace :
    InnerProductSpace ℂ Harm1 :=
  integratedCohomologyDeterminantHarmonicOneInnerProductSpace C σ hSmooth L P A H

/-- Coordinates in the already constructed actual harmonic orthonormal bases. -/
def complexFibreIntegratedHarmonicDeterminantCoordinate : DetHarm ≃ₗ[ℂ] ℂ :=
  detLineCoordinate (V := Harm0) (W := Harm1) (hb0).toBasis (hb1).toBasis

local notation "hcoord" => complexFibreIntegratedHarmonicDeterminantCoordinate C σ hSmooth L P A H

instance complexFibreIntegratedHarmonicDeterminantNormedAddCommGroup :
    NormedAddCommGroup DetHarm :=
  complexCoordinateNormedAddCommGroup (V := DetHarm) hcoord

instance complexFibreIntegratedHarmonicDeterminantInnerProductSpace :
    InnerProductSpace ℂ DetHarm :=
  complexCoordinateInnerProductSpace (V := DetHarm) hcoord

/-- The harmonic norm is the accepted explicit norm in the mapped bases. -/
@[simp] theorem complexFibreIntegratedHarmonicDeterminant_norm_eq (t : DetHarm) :
    ‖t‖ = NH t := rfl

theorem complexFibreIntegratedHarmonicDeterminant_inner (t u : DetHarm) :
    ⟪t, u⟫_ℂ = ⟪hcoord t, hcoord u⟫_ℂ := rfl

def complexFibreIntegratedHarmonicDeterminantCoordinateIsometry : DetHarm ≃ₗᵢ[ℂ] ℂ :=
  { hcoord with norm_map' := fun _ => rfl }

instance complexFibreIntegratedHarmonicDeterminantFiniteDimensional :
    FiniteDimensional ℂ DetHarm := (hcoord).symm.finiteDimensional

/-- Bundle precisely the accepted harmonic determinant map, using its proved
norm equality rather than supplying a new isometry hypothesis. -/
def complexFibreIntegratedCohomologyDeterminantIsometryHarmonic : DetH ≃ₗᵢ[ℂ] DetHarm where
  toLinearEquiv := T
  norm_map' t :=
    (complexFibreIntegratedHarmonicDeterminant_norm_eq C σ hSmooth L P A H (T t)).trans
      ((complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm C σ hSmooth L P A H t).trans
        (complexFibreIntegratedCohomologyDeterminant_norm_eq C σ hSmooth L P A H t).symm)

@[simp] theorem complexFibreIntegratedCohomologyDeterminantIsometryHarmonic_toLinearEquiv :
    (complexFibreIntegratedCohomologyDeterminantIsometryHarmonic C σ hSmooth L P A H).toLinearEquiv =
      T := rfl

end ArithCoh.Archimedean
