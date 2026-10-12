module

public import RequestProject.Archimedean.ComplexFibreIntegratedH0Metric
public import RequestProject.Archimedean.ComplexFibreIntegratedH1Metric
public import RequestProject.FiniteHermitian.DeterminantMap

public import Lean.LibrarySuggestions.Basic

-- Lean 4.28 suggestion-index export times out in this module.
-- Exclude these explicit theorem names only from retrieval metadata;
-- statements, proofs, and kernel checking remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminant_finrank"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantNorm_nonneg"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantNorm_eq_zero"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantNorm_add_le"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantNorm_smul"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantNorm_basis_independent"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantEquivHarmonic_tmul"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm_any_basis"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm"


/-! The determinant line of the actual integrated finite H0 and H1.
Its degree-zero metric is the A H pairing, and its degree-one metric is the
actual weak quotient norm. Existing top-exterior/tensor-dual constructions
and their isometric transport theorem supply the determinant norm and the
harmonic comparison. No Quillen normalization, anomaly, or GAGA comparison
is asserted. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian
open scoped InnerProductSpace TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedCohomologyDeterminantPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "IH1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "Harm0" => complexFibreIntegratedHarmonicKernel C σ hSmooth L P A H
local notation "Harm1" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "e0" => complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H
local notation "e1" => complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H
local notation "n0" => Module.finrank ℂ IH0
local notation "n1" => Module.finrank ℂ IH1

local instance integratedCohomologyDeterminantH0Finite : FiniteDimensional ℂ IH0 :=
  complexFibreLineDolbeaultH0_finiteDimensional C σ hSmooth L P A H

/-- Orthonormal bases are constructed from the already proved finite-dimensional
actual cohomology carriers; no basis is supplied as analytic data. -/
def complexFibreIntegratedH0OrthonormalBasis : OrthonormalBasis (Fin n0) ℂ IH0 :=
  stdOrthonormalBasis ℂ IH0

def complexFibreIntegratedH1OrthonormalBasis : OrthonormalBasis (Fin n1) ℂ IH1 :=
  stdOrthonormalBasis ℂ IH1

local notation "b0" => complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A H
local notation "b1" => complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A H

/-- The actual top exterior power of H0 tensored with the dual top exterior
power of H1, with the correct contravariant degree-one factor. -/
abbrev ComplexFibreIntegratedCohomologyDeterminantLine := DetLine n0 n1 IH0 IH1

abbrev ComplexFibreIntegratedHarmonicDeterminantLine := DetLine n0 n1 Harm0 Harm1

local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "DetHarm" => ComplexFibreIntegratedHarmonicDeterminantLine C σ hSmooth L P A H

def complexFibreIntegratedCohomologyDeterminantCoordinate : DetH ≃ₗ[ℂ] ℂ :=
  detLineCoordinate (b0).toBasis (b1).toBasis

theorem complexFibreIntegratedCohomologyDeterminant_finrank :
    Module.finrank ℂ DetH = 1 := by
  simpa only [Module.finrank_self] using
    (complexFibreIntegratedCohomologyDeterminantCoordinate C σ hSmooth L P A H).finrank_eq

/-- The existing basis-independent Hermitian determinant norm applied to the
actual integrated H0/H1 metrics. -/
def complexFibreIntegratedCohomologyDeterminantNorm (t : DetH) : ℝ :=
  detLineNorm b0 b1 t

theorem complexFibreIntegratedCohomologyDeterminantNorm_nonneg (t : DetH) :
    0 ≤ complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
  detLineNorm_nonneg b0 b1 t

@[simp] theorem complexFibreIntegratedCohomologyDeterminantNorm_eq_zero (t : DetH) :
    complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t = 0 ↔ t = 0 :=
  detLineNorm_eq_zero b0 b1 t

theorem complexFibreIntegratedCohomologyDeterminantNorm_add_le (t u : DetH) :
    complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H (t+u) ≤
      complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t +
      complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H u :=
  detLineNorm_add_le b0 b1 t u

@[simp] theorem complexFibreIntegratedCohomologyDeterminantNorm_smul (z : ℂ) (t : DetH) :
    complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H (z • t) =
      ‖z‖ * complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
  detLineNorm_smul b0 b1 z t

/-- Any orthonormal cohomology bases compute exactly the same actual norm. -/
theorem complexFibreIntegratedCohomologyDeterminantNorm_basis_independent
    (c0 : OrthonormalBasis (Fin n0) ℂ IH0)
    (c1 : OrthonormalBasis (Fin n1) ℂ IH1) (t : DetH) :
    detLineNorm c0 c1 t =
      complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
  detLineNorm_basis_independent b0 c0 b1 c1 t

/-- The harmonic determinant map uses the actual degreewise isometries,
with the inverse exterior map in the dual degree-one factor. -/
def complexFibreIntegratedCohomologyDeterminantEquivHarmonic : DetH ≃ₗ[ℂ] DetHarm :=
  detLineMap (e0).toLinearEquiv (e1).toLinearEquiv

@[simp] theorem complexFibreIntegratedCohomologyDeterminantEquivHarmonic_tmul
    (x : ⋀[ℂ]^n0 IH0) (φ : Module.Dual ℂ (⋀[ℂ]^n1 IH1)) :
    complexFibreIntegratedCohomologyDeterminantEquivHarmonic C σ hSmooth L P A H
        (x ⊗ₜ[ℂ] φ) =
      exteriorMapEquiv n0 (e0).toLinearEquiv x ⊗ₜ[ℂ]
        (φ.comp (exteriorMapEquiv n1 (e1).toLinearEquiv).symm.toLinearMap) := rfl

/- Reuse the producers' exact inherited harmonic structures. These caches
keep inference from unfolding the full graph and adjoint graph while matching
the degreewise isometries against the determinant norm lemmas. -/
local instance integratedCohomologyDeterminantHarmonicZeroModule : Module ℂ Harm0 :=
  Submodule.module Harm0

local instance integratedCohomologyDeterminantHarmonicOneModule : Module ℂ Harm1 :=
  integratedH1MetricHarmonicModule C σ hSmooth L P A H

local instance integratedCohomologyDeterminantHarmonicOneSMul : SMul ℂ Harm1 :=
  integratedH1MetricHarmonicSMul C σ hSmooth L P A H

local instance integratedCohomologyDeterminantHarmonicZeroInnerProductSpace :
    InnerProductSpace ℂ Harm0 :=
  integratedH0MetricHarmonicInnerProductSpace C σ hSmooth L P A H

local instance integratedCohomologyDeterminantHarmonicOneInnerProductSpace :
    InnerProductSpace ℂ Harm1 :=
  integratedH1MetricHarmonicInnerProductSpace C σ hSmooth L P A H

/-- Actual harmonic orthonormal bases, with both endpoint carriers fixed before
mapping through the already proved H0 and H1 isometries. -/
def complexFibreIntegratedHarmonicZeroOrthonormalBasis :
    OrthonormalBasis (Fin n0) ℂ Harm0 :=
  OrthonormalBasis.map (E := IH0) (G := Harm0) b0 e0

def complexFibreIntegratedHarmonicOneOrthonormalBasis :
    OrthonormalBasis (Fin n1) ℂ Harm1 :=
  OrthonormalBasis.map (E := IH1) (G := Harm1) b1 e1

local notation "hb0" => complexFibreIntegratedHarmonicZeroOrthonormalBasis C σ hSmooth L P A H
local notation "hb1" => complexFibreIntegratedHarmonicOneOrthonormalBasis C σ hSmooth L P A H

/-- The harmonic norm uses the actual mapped orthonormal bases. -/
def complexFibreIntegratedHarmonicDeterminantNorm (t : DetHarm) : ℝ :=
  detLineNorm (V := Harm0) (W := Harm1) hb0 hb1 t

/-- The same exact equality holds for any harmonic orthonormal bases. -/
theorem complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm_any_basis
    (c0 : OrthonormalBasis (Fin n0) ℂ Harm0)
    (c1 : OrthonormalBasis (Fin n1) ℂ Harm1) (t : DetH) :
    detLineNorm c0 c1
      (complexFibreIntegratedCohomologyDeterminantEquivHarmonic C σ hSmooth L P A H t) =
      complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
  detLineNorm_detLineMap_basis_independent
    (V0 := IH0) (V1 := IH1) (W0 := Harm0) (W1 := Harm1) b0 b1 c0 c1 e0 e1 t

/-- The named mapped bases specialize the preceding arbitrary-basis theorem.
This keeps their constructed isometries opaque at the norm-comparison boundary. -/
theorem complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm (t : DetH) :
    complexFibreIntegratedHarmonicDeterminantNorm C σ hSmooth L P A H
      (complexFibreIntegratedCohomologyDeterminantEquivHarmonic C σ hSmooth L P A H t) =
      complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
  complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm_any_basis
    C σ hSmooth L P A H hb0 hb1 t

end ArithCoh.Archimedean
