module

public import RequestProject.Archimedean.ComplexFibreAnalyticSerreEquivalence
public import RequestProject.Archimedean.ComplexFibreHarmonicSerrePairing
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The actual analytic Serre perfect pairing, with its oriented factor

The constructed anti-linear correspondence with complementary holomorphic
sections and Hermitian Riesz duality on actual finite-dimensional H1 give a
complex-linear identification of those sections with the algebraic dual of
H1. Multiplication by 2i retains the literal dbarz wedge dz orientation.
The resulting perfect pairing agrees with the actual integral on the proved
original smooth harmonic representatives. Its transport to intrinsic sheaf
H1 uses the existing comparison, without any algebraic GAGA assertion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean

/-- Finite-dimensional Hermitian Riesz representation, with the algebraic
dual as codomain. The continuity identification is the standard proved one. -/
def finiteHermitianRieszAlgebraic (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    V ≃ₗ⋆[ℂ] Module.Dual ℂ V :=
  (InnerProductSpace.toDual ℂ V).toLinearEquiv.trans
    (LinearMap.toContinuousLinearMap :
      (V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (V →L[ℂ] ℂ)).symm

theorem finiteHermitianRieszAlgebraic_apply (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (v w : V) :
    finiteHermitianRieszAlgebraic V v w = ⟪v, w⟫_ℂ := rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance analyticSerrePerfectPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth L
local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "eH" => complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H
local notation "eC" => complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth L H P A
local notation "J" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H

local notation "Graph" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H

/- Cache the actual inherited graph/kernel structures at their typed carriers. -/
local instance analyticSerreGraphModule : Module ℂ Graph := Submodule.module Graph
local instance analyticSerreHarmonicModule : Module ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.module (LinearMap.ker (Dstar).toLinearMap)
local instance analyticSerreGraphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph
local instance analyticSerreHarmonicInnerProductSpace :
    InnerProductSpace ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.innerProductSpace (LinearMap.ker (Dstar).toLinearMap)

/-- Complementary holomorphic sections identify with the actual H1 dual.
The two conjugate-linear maps compose linearly, and the factor 2i is the
proved oriented wedge factor, not a normalization chosen independently. -/
def complexFibreComplementaryHolomorphicEquivH1Dual : Comp ≃ₗ[ℂ] Module.Dual ℂ H1 :=
  ((eC).symm.trans (finiteHermitianRieszAlgebraic H1)).trans
    (LinearEquiv.smulOfNeZero ℂ (Module.Dual ℂ H1) (2 * Complex.I)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-- The exact Hermitian formula, with the anti-linear argument first. -/
theorem complexFibreComplementaryHolomorphicEquivH1Dual_apply (t : Comp) (u : H1) :
    complexFibreComplementaryHolomorphicEquivH1Dual C σ hSmooth L P A H t u =
      (2 * Complex.I) * ⟪(eC).symm t, u⟫_ℂ := rfl

/-- The bilinear analytic Serre pairing on original Dolbeault H1 and actual
complementary holomorphic sections. -/
def complexFibreIntegratedAnalyticSerrePairing : H1 →ₗ[ℂ] Comp →ₗ[ℂ] ℂ :=
  (complexFibreComplementaryHolomorphicEquivH1Dual C σ hSmooth L P A H).toLinearMap.flip

theorem complexFibreIntegratedAnalyticSerrePairing_apply (u : H1) (t : Comp) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t =
      (2 * Complex.I) * ⟪(eC).symm t, u⟫_ℂ := rfl

/-- Perfectness follows from the constructed linear dual equivalence and
actual finite-dimensional H1 reflexivity, with no duality premise. -/
instance complexFibreIntegratedAnalyticSerrePairing_isPerfPair :
    (complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H).IsPerfPair := by
  unfold complexFibreIntegratedAnalyticSerrePairing
  infer_instance

/-- The equivalence in the other direction is the transpose of the same
actual oriented pairing. -/
def complexFibreIntegratedH1EquivComplementaryDual : H1 ≃ₗ[ℂ] Module.Dual ℂ Comp :=
  (complexFibreComplementaryHolomorphicEquivH1Dual C σ hSmooth L P A H).flip

theorem complexFibreIntegratedH1EquivComplementaryDual_apply (u : H1) (t : Comp) :
    complexFibreIntegratedH1EquivComplementaryDual C σ hSmooth L P A H u t =
      complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t := rfl

/-- The actual harmonic graph metric equals the input form metric. -/
theorem complexFibreIntegratedHarmonicOne_input_inner (g h : Harm) :
    ⟪J g.val, J h.val⟫_ℂ = ⟪g, h⟫_ℂ := by
  change ⟪J g.val, J h.val⟫_ℂ =
    ⟪J g.val, J h.val⟫_ℂ + ⟪Dstar g.val, Dstar h.val⟫_ℂ
  have hg : Dstar g.val = 0 := g.property
  rw [hg, inner_zero_left, add_zero]

theorem complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic (t : Comp) :
    eH ((eC).symm t) = complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t := by
  change eH ((eH).symm
    ((complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic C σ hSmooth L H P A).symm t)) = _
  rw [(eH).apply_symm_apply,
    complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic_symm_apply]

/-- The perfect pairing is the literal oriented integral on the original
smooth harmonic representatives of these genuine cohomology classes. -/
theorem complexFibreIntegratedAnalyticSerrePairing_eq_orientedIntegral (u : H1) (t : Comp) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t =
      complexFibreHarmonicSerrePairing C σ hSmooth L P A H
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H (eH u))
        (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t) := by
  rw [complexFibreIntegratedAnalyticSerrePairing_apply,
    complexFibreHarmonicSerrePairing_eq_inner,
    complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2,
    complexFibreIntegratedHarmonicOne_input_inner]
  have he := complexFibreIntegratedH1_inner C σ hSmooth L P A H ((eC).symm t) u
  change ⟪(eC).symm t, u⟫_ℂ = ⟪eH ((eC).symm t), eH u⟫_ℂ at he
  rw [complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic] at he
  exact congrArg (fun z : ℂ => (2 * Complex.I) * z) he

variable (hL : LocallyRankOne L)

local notation "SH1" => ComplexFibreIntegratedSheafH1 C σ hSmooth L P A H hL
local notation "eS" => complexFibreIntegratedH1EquivSheafH1 C σ hSmooth L P A H hL

/-- Intrinsic holomorphic-sheaf H1 has the same actual analytic dual, by
transport along the established Dolbeault/sheaf comparison. -/
def complexFibreIntegratedSheafH1EquivComplementaryDual : SH1 ≃ₗ[ℂ] Module.Dual ℂ Comp :=
  (eS).symm.trans
    (complexFibreIntegratedH1EquivComplementaryDual C σ hSmooth L P A H)

/-- The intrinsic sheaf pairing evaluates through the original proved
comparison, so its oriented normalization is unchanged. -/
theorem complexFibreIntegratedSheafH1EquivComplementaryDual_apply (u : SH1) (t : Comp) :
    complexFibreIntegratedSheafH1EquivComplementaryDual C σ hSmooth L P A H hL u t =
      complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H ((eS).symm u) t := rfl

end ArithCoh.Archimedean
