import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSections
import RequestProject.Archimedean.H1BaseChange.AffinePullbackSectionGeneratorNaturality
import OriginalPointUnitAugmentation
import RequestProject.SerreLambda.ExtConormalOverlap
import FaltingsRREquationResolutionScalarExtension
import RequestProject.RelativeCanonical.RegularSequenceBridge
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Flat.Localization
import FaltingsRREquationResolutionExtCoordinate
import RequestProject.SerreLambda.CommonTwistAffineComparison
import RequestProject.SerreLambda.CommonTwistPolyComparison
import FaltingsRRPointHomogeneousComparison
import FaltingsRRIndexedPointLaurentCocycle
import RequestProject.SerreLambda.ArithmeticS3BComparison
import RequestProject.SerreLambda.PolyTotalTraceNaturality
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import RequestProject.Archimedean.ProjectiveOriginalScalarPolynomialEquiv
import RequestProject.Archimedean.ComplexProjectiveAmbientDifferentialTransport
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Fin.Tuple.Basic
import RequestProject.Archimedean.ComplexFibreChartIdealExtension
import RequestProject.PNSerreDuality.S3BAffineProjectiveResolution
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! SOURCE ONLY, UNCOMPILED. Actual data and original-arrow proof bodies for
ONE retained original split point. No independent complex S3B resolution is
chosen. All source degrees and matrices come from the original arithmetic
curve-unit S3B resolution. Alpha is DEFINED below by the original augmentation
and actual point map; it is not a free coefficient or a normalization input.

This file does NOT assert the still missing original dt/t Yoneda/roof
attachment, integral perfectness, or trace-one. The exact residual application
is written at the end. No compiler or dependency build has been run. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.TwistGeneration
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.RRPointChartApplication
open scoped Classical BigOperators
namespace ArithCoh.Faltings.RRPointOriginalApplication

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "GX" => arithmeticSerrePushforward C₀ O hO
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- The point is exactly the original support component, not a replacement. -/
private abbrev originalPoint (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  primeHorizontalOriginalPoint C₀ E σ k
private abbrev originalAmbientPoint (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPoint C E σ k).val ≫ complexFibreProjectiveEmbedding C₀ σ

/-- Choose the witness of the CLOSED original UNIT augmentation theorem.
The chart ideal theorem is applied to this SAME q below, not re-chosen. -/
private def originalPointChart (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin (C.dimension+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (primeHorizontalOriginalPoint_unitAugmentation C₀ E σ k).choose

private def originalPointChartLift (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    AffineSchemePoint (X := complexProjectiveAmbient C₀ σ)
      (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
      (complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (primeHorizontalOriginalPoint_unitAugmentation C₀ E σ k).choose_spec.choose

private theorem originalPointChartLift_comp (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointChartLift C E σ k).val ≫
      (complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k)).ι =
        originalAmbientPoint C E σ k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (primeHorizontalOriginalPoint_unitAugmentation C₀ E σ k).choose_spec.choose_spec.1

private abbrev originalPointArithmetic (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPoint C E σ k).val ≫ complexFibreι C₀ σ

private theorem originalPointArithmetic_mem (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ⊤ ≤ (originalPointArithmetic C E σ k) ⁻¹ᵁ
      (C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x hx
  have hqx := congrArg (fun f => f x) (originalPointChartLift_comp C E σ k)
  have hxq : originalAmbientPoint C E σ k x ∈
      complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k) := by
    rw [← hqx]
    exact (originalPointChartLift C E σ k).val x |>.property
  change (originalPointArithmetic C E σ k ≫ C.embedding) x ∈ _
  have hp : originalPointArithmetic C E σ k ≫ C.embedding =
      originalAmbientPoint C E σ k ≫ complexProjectiveAmbientProjection C₀ σ := by
    simp only [originalPointArithmetic, originalAmbientPoint, Category.assoc,
      complexFibreProjectiveEmbedding_projection]
  rw [hp]
  exact hxq

/-- Actual scalar evaluation on the original curve chart. -/
private def originalPointScalar (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(C.X, C.embedding ⁻¹ᵁ
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (canonicalSectionScalarMap (originalPointArithmetic C E σ k)
    (C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
    (originalPointArithmetic_mem C E σ k)).hom

/-- All ranks/degrees are those of the ORIGINAL arithmetic resolution. -/
private abbrev originalRank (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (resolutionPresentation (𝓞 K) C.dimension GX n).rank
private abbrev originalDegree (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (resolutionPresentation (𝓞 K) C.dimension GX n).degree

private def originalResolutionFrame (k : J) (n : ℕ)
    (b : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(resolutionTerm (𝓞 K) C.dimension GX n,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (twistSumι (𝓞 K) C.dimension
    (fun _ : Fin (originalRank C n) => -(originalDegree C n : ℤ)) b).app _
      (chartFrame (-(originalDegree C n : ℤ)) (originalPointChart C E σ k))

/-- Literal original augmentation frame, before evaluating at the point. -/
private def originalAugmentationFrame (k : J) (b : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(C.X, C.embedding ⁻¹ᵁ
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (resolutionπ (𝓞 K) C.dimension GX 0).app _
    (originalResolutionFrame C E σ k 0 b)

/-- This is the requested alpha. Its value is fixed by the actual resolutionπ,
the actual original chart frame Xi^(-d0), and the original point evaluation. -/
private def originalPointAlpha (k : J) (b : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointScalar C E σ k (originalAugmentationFrame C E σ k b)

/-- Native chart coefficient of the ORIGINAL S3B differential on its frame. -/
private def originalDifferentialChartCoefficient (k : J) (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(space (𝓞 K) C.dimension,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  twistCoord (-(originalDegree C n : ℤ)) (originalPointChart C E σ k) le_rfl
    ((twistSumπ (𝓞 K) C.dimension
      (fun _ : Fin (originalRank C n) => -(originalDegree C n : ℤ)) b).app _
      ((s3bTwistDifferential (𝓞 K) C.dimension GX n).app _
        (originalResolutionFrame C E σ k (n+1) a)))

private theorem originalDifferential_frame (k : J) (n : ℕ)
    (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (s3bTwistDifferential (𝓞 K) C.dimension GX n).app _
      (originalResolutionFrame C E σ k (n+1) a) =
      ∑ b, originalDifferentialChartCoefficient C E σ k n b a •
        originalResolutionFrame C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [twistSum_app_decomp
    (fun _ : Fin (originalRank C n) => -(originalDegree C n : ℤ))]
  apply Finset.sum_congr rfl
  intro b hb
  have hframe :
      (twistSumπ (𝓞 K) C.dimension
        (fun _ : Fin (originalRank C n) => -(originalDegree C n : ℤ)) b).app _
        ((s3bTwistDifferential (𝓞 K) C.dimension GX n).app _
          (originalResolutionFrame C E σ k (n+1) a)) =
      originalDifferentialChartCoefficient C E σ k n b a •
        chartFrame (-(originalDegree C n : ℤ)) (originalPointChart C E σ k) := by
    apply (twistCoord (-(originalDegree C n : ℤ))
      (originalPointChart C E σ k) le_rfl).injective
    simp only [map_smul, chartFrame, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
    rfl
  rw [hframe, Scheme.Modules.Hom.app_smul]
  rfl

/-- The actual evaluated first relation. This follows from ORIGINAL π∘d=0,
not from a freely supplied polynomial augmentation condition. -/
private theorem originalPointAlpha_relation (k : J)
    (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∑ b, originalPointScalar C E σ k
        ((C.embedding.app
          (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)))
            (originalDifferentialChartCoefficient C E σ k 0 b a)) *
      originalPointAlpha C E σ k b = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hzero := congrArg
    (fun f => f.app
      (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      (originalResolutionFrame C E σ k 1 a))
    (s3bTwistDifferential_comp_presentation (𝓞 K) C.dimension GX 0)
  change (resolutionπ (𝓞 K) C.dimension GX 0).app _
    ((s3bTwistDifferential (𝓞 K) C.dimension GX 0).app _
      (originalResolutionFrame C E σ k 1 a)) = 0 at hzero
  rw [originalDifferential_frame] at hzero
  simp only [map_sum, Scheme.Modules.Hom.app_smul] at hzero
  have hsection :
      (∑ b, (C.embedding.app
        (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)))
          (originalDifferentialChartCoefficient C E σ k 0 b a) *
          originalAugmentationFrame C E σ k b) = 0 := hzero
  have heval := congrArg (originalPointScalar C E σ k) hsection
  simpa only [map_sum, map_mul, map_zero, originalPointAlpha] using heval

/-- Coefficient extension of the ORIGINAL S3B matrices, not a fresh resolution. -/
private def originalPointLaurentScalarMap :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LR (𝓞 K) C.dimension →+* LR ℂ C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  AddMonoidAlgebra.mapRangeRingHom (Fin (C.dimension+1) → ℤ)
    (σ.comp (algebraMap (𝓞 K) K))

private def originalPointPolyData :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    PolyData ℂ C.dimension := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let P := s3bPolyData (𝓞 K) C.dimension GX
    (by have h := C.codimension_add_one; omega)
  let c := originalPointLaurentScalarMap C σ
  refine
    { rank := P.rank
      deg := P.deg
      mat := fun j b a => c (toLaurentAlg (P.mat j b a))
      mat_poly := ?_
      mat_mul := ?_ }
  · intro j b a α hα
    apply P.mat_poly j b a α
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have hne := Finsupp.mem_support_iff.mp hα
    apply hne
    change (σ.comp (algebraMap (𝓞 K) K)) ((P.mat j b a) α) = 0
    rw [hz, map_zero]
  · intro j b a hb ha
    have h := congrArg c (P.mat_mul j b a hb ha)
    simpa only [map_sum, map_mul, map_zero] using h

private theorem originalPointPolyData_degree (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointPolyData C σ).deg (-(n : ℤ)) = -(originalDegree C n : ℤ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  s3bDeg_nat (𝓞 K) C.dimension GX n rfl

/-- Reuse the EXISTING LaurentEmbed exponent map and polynomial embedding.
These are aliases, not another exponent/reindexing algebra construction. -/
private abbrev originalPointExponent :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ArithCoh.PNCoh.expHom C.dimension
private theorem originalPointExponent_injective :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Function.Injective (originalPointExponent C) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ArithCoh.PNCoh.expHom_injective
private abbrev originalPointPolynomialEmbedding :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ArithCoh.PNCoh.polyToL ℂ C.dimension
private theorem originalPointPolynomialEmbedding_injective :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Function.Injective (originalPointPolynomialEmbedding C) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ArithCoh.PNCoh.polyToL_injective

/-- The ORIGINAL coefficient-extended S3B entry, reindexed without a choice. -/
private def originalPointPolynomialMatrix (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Finsupp.comapDomain (originalPointExponent C)
    ((originalPointPolyData C σ).mat (-(n : ℤ)) b a)
    (originalPointExponent_injective C).injOn

private theorem originalPointPolynomialMatrix_laurent (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPolynomialEmbedding C (originalPointPolynomialMatrix C σ n b a) =
      toLaurentAlg ((originalPointPolyData C σ).mat (-(n : ℤ)) b a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Finsupp.mapDomain_comapDomain (originalPointExponent C)
    (originalPointExponent_injective C)
  intro α hα
  have hpos := ((originalPointPolyData C σ).mat_poly (-(n : ℤ)) b a α hα).1
  refine ⟨Finsupp.equivFunOnFinite.symm (fun v => (α v).toNat), ?_⟩
  ext v
  exact Int.toNat_of_nonneg (hpos v)

/-- Exact coefficient degree, including the case that the difference is
negative: then this implication forces every coefficient to be zero. -/
private theorem originalPointPolynomialMatrix_degree (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1)))
    (m : Fin (C.dimension+1) →₀ ℕ)
    (hm : m ∈ (originalPointPolynomialMatrix C σ n b a).support) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ v, (m v : ℤ)) = (originalDegree C (n+1) : ℤ)-originalDegree C n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hα : originalPointExponent C m ∈
      ((originalPointPolyData C σ).mat (-(n : ℤ)) b a).support :=
    Finsupp.mem_support_iff.mpr (Finsupp.mem_support_iff.mp hm)
  have hd := ((originalPointPolyData C σ).mat_poly (-(n : ℤ)) b a _ hα).2
  rw [originalPointPolyData_degree,
    show -(n : ℤ)-1=-((n+1 : ℕ) : ℤ) by omega,
    originalPointPolyData_degree] at hd
  change (∑ v, (m v : ℤ)) = _ at hd
  linarith

/-- Consecutive actual polynomial matrices multiply to zero because the
SAME original S3B Laurent matrices do; no graded-module exactness is assumed. -/
private theorem originalPointPolynomialMatrix_squared (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+2))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t : Fin (originalRank C (n+1)),
      originalPointPolynomialMatrix C σ n b t *
        originalPointPolynomialMatrix C σ (n+1) t a) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply originalPointPolynomialEmbedding_injective C
  simp only [map_sum, map_mul, map_zero, originalPointPolynomialMatrix_laurent]
  have h := (originalPointPolyData C σ).mat_mul (-(n : ℤ)) b a
    (by simpa only [originalPointPolyData, s3bRank_nat] using b.isLt)
    (by simpa only [originalPointPolyData,
      show -(n : ℤ)-1-1=-((n+2 : ℕ) : ℤ) by omega, s3bRank_nat] using a.isLt)
  rw [show -(n : ℤ)-1=-((n+1 : ℕ) : ℤ) by omega] at h
  change (∑ t ∈ Finset.range (originalRank C (n+1)),
    toLaurentAlg ((originalPointPolyData C σ).mat (-(n : ℤ)) b t) *
    toLaurentAlg ((originalPointPolyData C σ).mat (-((n+1 : ℕ) : ℤ)) t a))=0 at h
  simpa only [Fin.sum_univ_eq_sum_range] using h

/-- The accepted indexed actual affine coordinates, with the SAME q. -/
private def originalPointCoordinates (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin C.dimension → ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let f := pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)
  let U := complexProjectiveAmbientChartOpen C₀ σ i
  letI : Algebra ℂ Γ(complexProjectiveAmbient C₀ σ,U) := affineSectionAlgebra f U
  let e := complexProjectiveAmbientPolynomialAlgEquiv C₀ σ i
  let φ := (AffineSchemePoint.toAffineComplexPoint (X := complexProjectiveAmbient C₀ σ)
    f (complexProjectiveAmbientChart_isAffine C₀ σ i)
    (originalPointChartLift C E σ k)).toAlgHom
  exact fun r => φ (e (MvPolynomial.X r))

/- SOURCE ONLY. Insert in RRPointOriginalApplication after
originalPointCoordinates. This uses only the ORIGINAL arithmetic S3B entry,
the actual Xi chart, and existing Laurent/dehomogenization maps. It does not
choose a map on the whole Laurent ring or invert any a_r. -/

private def originalArithmeticPolynomialMatrix (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) (𝓞 K) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Finsupp.comapDomain (ArithCoh.PNCoh.expHom C.dimension)
    (twistSumMat (𝓞 K) C.dimension
      (s3bTwistDifferential (𝓞 K) C.dimension GX n) b a)
    ArithCoh.PNCoh.expHom_injective.injOn

private theorem originalArithmeticPolynomialMatrix_laurent (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension
        (originalArithmeticPolynomialMatrix C n b a) =
      toLaurentAlg (twistSumMat (𝓞 K) C.dimension
        (s3bTwistDifferential (𝓞 K) C.dimension GX n) b a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Finsupp.mapDomain_comapDomain (ArithCoh.PNCoh.expHom C.dimension)
    ArithCoh.PNCoh.expHom_injective
  intro α hα
  have hpos := (twistSumMat_poly
    (by have h := C.codimension_add_one; omega)
    (s3bTwistDifferential (𝓞 K) C.dimension GX n) b a α hα).1
  refine ⟨Finsupp.equivFunOnFinite.symm (fun v => (α v).toNat), ?_⟩
  ext v
  exact Int.toNat_of_nonneg (hpos v)

/-- Extension of coefficients is entrywise; no new complex resolution. -/
private theorem originalPointPolynomialMatrix_map (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPolynomialMatrix C σ n b a =
      MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K))
        (originalArithmeticPolynomialMatrix C n b a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hm := s3bMat_nat (𝓞 K) C.dimension GX n rfl b a b.isLt a.isLt
  ext m
  change (σ.comp (algebraMap (𝓞 K) K))
      ((s3bMat (𝓞 K) C.dimension GX (-(n : ℤ)) b a)
        (ArithCoh.PNCoh.expHom C.dimension m)) = _
  rw [hm]
  rfl

/-- The exact original coefficient in the EXISTING Xi localization.
The exponent is d_(n+1)-d_n. It can be negative: the frame is a unit, and
no negative polynomial power is introduced. -/
private theorem originalDifferential_localization (k : J) (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let i :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  originalPointChart C E σ k
    let d := (originalDegree C (n+1) : ℤ) - originalDegree C n
    ArithCoh.PN.secToLoc (coordinate_mem (𝓞 K) C.dimension i) one_pos
        (originalDifferentialChartCoefficient C E σ k n b a) *
      ((ArithCoh.PN.frameUnit
        (show (MvPolynomial.X i : MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) =
          MvPolynomial.X i * 1 by simp) ^ d :
          (Localization.Away (MvPolynomial.X i :
            MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ) :
          Localization.Away (MvPolynomial.X i :
            MvPolynomial (Fin (C.dimension+1)) (𝓞 K))) =
      algebraMap _ _ (originalArithmeticPolynomialMatrix C n b a) := by
  dsimp only
  let i := originalPointChart C E σ k
  let f := twistSumEntry (𝓞 K) C.dimension
    (s3bTwistDifferential (𝓞 K) C.dimension GX n) b a
  have hs : chartSigma f i =
      ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension
        (originalArithmeticPolynomialMatrix C n b a) := by
    rw [chartSigma_eq f i 0]
    exact (originalArithmeticPolynomialMatrix_laurent C n b a).symm
  have he : Function.Injective
      (show Localization.Away (MvPolynomial.X i :
          MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) →+* LR (𝓞 K) C.dimension from
        by simpa only [Xprod, Finset.prod_singleton] using
          (ArithCoh.PNCoh.ell (R := 𝓞 K) ({i} : Finset (Fin (C.dimension+1))))) := by
    simpa only [Xprod, Finset.prod_singleton] using
      (ArithCoh.PNCoh.ell_injective (R := 𝓞 K) ({i} : Finset (Fin (C.dimension+1))))
  apply he
  -- This is the already proved sectionEquiv_val, not a new fraction model.
  simpa [chartSigma, Λ_apply, sectionEquiv_val, frameN, Xprod, stdInter,
    chartQuot, LinearEquiv.apply_symm_apply, twistRes_twistRes, twistRes_refl,
    twistSumEntry, originalDifferentialChartCoefficient, originalResolutionFrame,
    modules_comp_app, f, i, ArithCoh.PNCoh.ell_algebraMap] using hs

/-- Apply the EXISTING projectiveDehomLift to that exact fraction identity.
Xi maps to one. This works for every signed matrix degree and every point,
including points with vanishing non-denominator coordinates. -/
private theorem originalDifferential_dehom (k : J) (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let i :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  originalPointChart C E σ k
    projectiveDehomogenize (𝓞 K) C.dimension i
      (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
        (coordinate_mem (𝓞 K) C.dimension i) one_pos
        (originalDifferentialChartCoefficient C E σ k n b a)) =
      projectiveDehomEval (𝓞 K) C.dimension i
        (originalArithmeticPolynomialMatrix C n b a) := by
  dsimp only
  let i := originalPointChart C E σ k
  let η := projectiveDehomLift (𝓞 K) C.dimension i
  let u : (Localization.Away (MvPolynomial.X i :
      MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ :=
    ArithCoh.PN.frameUnit (show (MvPolynomial.X i :
      MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) = MvPolynomial.X i * 1 by simp)
  have hu : Units.map η.toMonoidHom u = 1 := by
    apply Units.ext
    change η (algebraMap _ _ (MvPolynomial.X i)) = 1
    simp [η, projectiveDehomLift, IsLocalization.Away.lift_eq]
  have hp := congrArg η (originalDifferential_localization C E σ k n b a)
  have hz : η ((u ^ ((originalDegree C (n+1) : ℤ)-originalDegree C n) :
      (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ) :
        Localization.Away (MvPolynomial.X i :
          MvPolynomial (Fin (C.dimension+1)) (𝓞 K))) = 1 := by
    change ((Units.map η.toMonoidHom (u ^ _)) :
      DehomogeneousPolynomial (𝓞 K) C.dimension i) = 1
    rw [map_zpow, hu, one_zpow]
    rfl
  dsimp only at hp
  rw [map_mul, hz, mul_one] at hp
  simpa only [projectiveDehomogenize, RingHom.comp_apply,
    ArithCoh.PN.secToLoc, ArithCoh.PN.secAwayG, basicSectionRingEquiv,
    η, projectiveDehomLift, IsLocalization.Away.lift_eq] using hp

/- SOURCE ONLY. Continuation for the SAME q and original scalar map. -/
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport

private def originalPointHomogeneousCoordinates (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin (C.dimension+1) → ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Fin.insertNth (originalPointChart C E σ k) 1 (originalPointCoordinates C E σ k)

private def originalPointAmbientEval (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(space (𝓞 K) C.dimension,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (MvPolynomial.aeval (originalPointCoordinates C E σ k)).toRingHom.comp
    (originalToPolynomial C₀ σ (originalPointChart C E σ k)).hom

private theorem originalPointAmbientEval_scalar (k : J) (r : 𝓞 K) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAmbientEval C E σ k
      (standardChartScalar (𝓞 K) C.dimension (originalPointChart C E σ k) r) =
      (σ.comp (algebraMap (𝓞 K) K)) r := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (MvPolynomial.aeval (originalPointCoordinates C E σ k))
    (originalToPolynomial C₀ σ (originalPointChart C E σ k)
      (originalScalarMap C₀ (originalPointChart C E σ k) r)) = _
  rw [originalToPolynomial_scalar]
  exact (MvPolynomial.aeval (originalPointCoordinates C E σ k)).commutes _

private theorem originalPointAmbientEval_coordinate (k : J)
    (v : Fin (C.dimension+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAmbientEval C E σ k
      (coordinateSection (𝓞 K) C.dimension (originalPointChart C E σ k) v) =
      originalPointHomogeneousCoordinates C E σ k v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine Fin.succAboveCases (originalPointChart C E σ k) ?_ (fun r => ?_) v
  · have h := coordinateSection_self (𝓞 K) C.dimension
      (originalPointChart C E σ k) (W := standardOpen (𝓞 K) C.dimension
        (originalPointChart C E σ k)) le_rfl
    simpa [originalPointHomogeneousCoordinates, ArithCoh.Geom.resO] using
      congrArg (originalPointAmbientEval C E σ k) h
  · simp only [originalPointAmbientEval, RingHom.comp_apply,
      originalToPolynomial_coordinate, MvPolynomial.aeval_X,
      originalPointHomogeneousCoordinates, Fin.insertNth_apply_succAbove]

/-- This epsilon is exactly the original point's actual section pullback,
not merely another algebra point with the same kernel. -/
private theorem originalPointAmbientEval_native (k : J)
    (s : Γ(space (𝓞 K) C.dimension,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAmbientEval C E σ k s =
      originalPointScalar C E σ k
        ((C.embedding.app (standardOpen (𝓞 K) C.dimension
          (originalPointChart C E σ k))) s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let U := complexProjectiveAmbientChartOpen C₀ σ i
  let f := pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C₀ σ,U) := affineSectionAlgebra f U
  let e := complexProjectiveAmbientPolynomialAlgEquiv C₀ σ i
  let φ := (AffineSchemePoint.toAffineComplexPoint f
    (complexProjectiveAmbientChart_isAffine C₀ σ i)
    (originalPointChartLift C E σ k)).toAlgHom
  have hev : φ.comp e.toAlgHom =
      MvPolynomial.aeval (originalPointCoordinates C E σ k) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  have hval : originalPointAmbientEval C E σ k s =
      φ ((complexProjectiveAmbientProjection C₀ σ).app
        (standardOpen (𝓞 K) C.dimension i) s) := by
    change (MvPolynomial.aeval (originalPointCoordinates C E σ k))
      (e.symm ((complexProjectiveAmbientProjection C₀ σ).app
        (standardOpen (𝓞 K) C.dimension i) s)) = _
    rw [← hev, AlgHom.comp_apply, AlgEquiv.apply_symm_apply]
  rw [hval]
  have hp : ((originalPointChartLift C E σ k).val ≫ U.ι) ≫
      complexProjectiveAmbientProjection C₀ σ =
        originalPointArithmetic C E σ k ≫ C.embedding := by
    rw [originalPointChartLift_comp]
    simp only [originalAmbientPoint, originalPointArithmetic, Category.assoc,
      complexFibreProjectiveEmbedding_projection]
  change AffineSchemePoint.toAffineComplexPoint f
      (complexProjectiveAmbientChart_isAffine C₀ σ i)
      (originalPointChartLift C E σ k)
      ((complexProjectiveAmbientProjection C₀ σ).app
        (standardOpen (𝓞 K) C.dimension i) s) = _
  rw [AffineSchemePoint.toAffineComplexPoint_apply]
  change _ = ((originalPointArithmetic C E σ k ≫ C.embedding).appLE
    (standardOpen (𝓞 K) C.dimension i) ⊤
    (originalPointArithmetic_mem C E σ k) ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s
  rw [← hp]
  simp only [Scheme.Hom.comp_appLE, Scheme.Opens.ι_appLE,
    AffineSchemePoint.sectionEvaluation, Scheme.Opens.topIso_inv,
    CommRingCat.hom_comp, RingHom.comp_apply, Category.assoc,
    Scheme.Hom.appLE, ← Functor.map_comp]

private def originalPointDehomEval (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    DehomogeneousPolynomial (𝓞 K) C.dimension (originalPointChart C E σ k) →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.eval₂Hom
    ((σ.comp (algebraMap (𝓞 K) K)).comp
      (RingEquiv.ofBijective (constants (𝓞 K) C.dimension)
        (constants_bijective (𝓞 K) C.dimension)).symm.toRingHom)
    (fun v => originalPointHomogeneousCoordinates C E σ k v.val)

/-- Existing dehomogenization recovers the SAME actual point evaluation on
all chart sections, by the already constructed scalar/coordinate algebra. -/
private theorem originalPointDehomEval_section (k : J)
    (s : Γ(space (𝓞 K) C.dimension,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointDehomEval C E σ k
      (projectiveDehomogenize (𝓞 K) C.dimension (originalPointChart C E σ k)
        (basicSectionRingEquiv (𝓞 K) C.dimension
          (MvPolynomial.X (originalPointChart C E σ k))
          (coordinate_mem (𝓞 K) C.dimension (originalPointChart C E σ k)) one_pos s)) =
      originalPointAmbientEval C E σ k s := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
  let e := projectiveOriginalScalarPolynomialAlgEquiv (𝓞 K) C.dimension i
  let λ := (originalPointDehomEval C E σ k).comp
    ((projectiveDehomogenize (𝓞 K) C.dimension i).comp
      (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
        (coordinate_mem (𝓞 K) C.dimension i) one_pos).toRingHom)
  have hh : λ.comp e.toRingHom = (originalPointAmbientEval C E σ k).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change λ (e (MvPolynomial.C r)) = originalPointAmbientEval C E σ k (e (MvPolynomial.C r))
      rw [e.commutes]
      change originalPointDehomEval C E σ k
        (projectiveDehomogenize (𝓞 K) C.dimension i
          (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
            (coordinate_mem (𝓞 K) C.dimension i) one_pos
            (standardChartScalar (𝓞 K) C.dimension i r))) = _
      rw [basicSectionRingEquiv_standardChartScalar,
        projectiveDehomogenize_scalar, originalPointAmbientEval_scalar]
      simp [originalPointDehomEval]
    · intro v
      change λ (e (MvPolynomial.X v)) = originalPointAmbientEval C E σ k (e (MvPolynomial.X v))
      rw [projectiveOriginalScalarPolynomialAlgEquiv_X]
      change originalPointDehomEval C E σ k
        (projectiveDehomogenize (𝓞 K) C.dimension i
          (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
            (coordinate_mem (𝓞 K) C.dimension i) one_pos
            (coordinateSection (𝓞 K) C.dimension i v.val))) = _
      rw [basicSectionRingEquiv_coordinateSection,
        projectiveDehomogenize_coordinate, originalPointAmbientEval_coordinate]
      exact MvPolynomial.eval₂Hom_X _ _ _
  obtain ⟨p, rfl⟩ := e.surjective s
  exact RingHom.congr_fun hh p

private theorem originalPointDehomEval_polynomial (k : J)
    (p : MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointDehomEval C E σ k
      (projectiveDehomEval (𝓞 K) C.dimension (originalPointChart C E σ k) p) =
      MvPolynomial.eval₂ (σ.comp (algebraMap (𝓞 K) K))
        (originalPointHomogeneousCoordinates C E σ k) p := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hh : (originalPointDehomEval C E σ k).comp
      (projectiveDehomEval (𝓞 K) C.dimension (originalPointChart C E σ k)) =
      MvPolynomial.eval₂Hom (σ.comp (algebraMap (𝓞 K) K))
        (originalPointHomogeneousCoordinates C E σ k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [originalPointDehomEval, projectiveDehomEval]
    · intro v
      refine Fin.succAboveCases (originalPointChart C E σ k) ?_ (fun r => ?_) v
      · simp [projectiveDehomEval, projectiveDehomVariable,
          originalPointHomogeneousCoordinates]
      · simp [projectiveDehomEval, projectiveDehomVariable,
          originalPointDehomEval, originalPointHomogeneousCoordinates,
          Fin.succAbove_ne]
  exact RingHom.congr_fun hh p

/-- The actual matrix evaluated at the actual point equals the actual native
chart coefficient. All original presentation and augmentation data are fixed. -/
private theorem originalPointPolynomialMatrix_evaluation (k : J) (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
      (originalPointPolynomialMatrix C σ n b a) =
      originalPointScalar C E σ k
        ((C.embedding.app (standardOpen (𝓞 K) C.dimension
          (originalPointChart C E σ k)))
          (originalDifferentialChartCoefficient C E σ k n b a)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointPolynomialMatrix_map, ← MvPolynomial.eval₂_eq_eval_map]
  rw [← originalPointDehomEval_polynomial,
    ← originalDifferential_dehom, originalPointDehomEval_section,
    originalPointAmbientEval_native]

/-- Literal original polynomial first relation, now with the SAME alpha.
No augmentation-zero hypothesis is supplied to the subsequent lifting. -/
private theorem originalPointAlpha_polynomial_relation (k : J)
    (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ b, MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
      (originalPointPolynomialMatrix C σ 0 b a) * originalPointAlpha C E σ k b) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp_rw [originalPointPolynomialMatrix_evaluation]
  exact originalPointAlpha_relation C E σ k a

/-- The precise homogeneous family in the fixed ambient coordinates. -/
private def originalPointEquations (k : J) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.X ((originalPointChart C E σ k).succAbove r) -
    MvPolynomial.C (originalPointCoordinates C E σ k r) *
      MvPolynomial.X (originalPointChart C E σ k)

/-- The actual triangular coordinate change fixing Xi. Only polynomial
substitution is used, so coordinates a_r=0 cause no Laurent evaluation. -/
private def originalPointUntwist (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.aeval (Fin.insertNth (originalPointChart C E σ k)
    (MvPolynomial.X (originalPointChart C E σ k))
    (fun r => MvPolynomial.X ((originalPointChart C E σ k).succAbove r) +
      MvPolynomial.C (originalPointCoordinates C E σ k r) *
        MvPolynomial.X (originalPointChart C E σ k)))

private def originalPointTwist (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.aeval (Fin.insertNth (originalPointChart C E σ k)
    (MvPolynomial.X (originalPointChart C E σ k))
    (fun r => originalPointEquations C E σ k r))

private theorem originalPointUntwist_twist (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointUntwist C E σ k).comp (originalPointTwist C E σ k) =
      AlgHom.id ℂ (MvPolynomial (Fin (C.dimension+1)) ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply MvPolynomial.algHom_ext
  intro v
  refine Fin.succAboveCases (originalPointChart C E σ k) ?_ (fun r => ?_) v
  · simp [originalPointUntwist, originalPointTwist, originalPointEquations]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, originalPointTwist,
      originalPointUntwist, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove,
      originalPointEquations, map_sub, map_mul, MvPolynomial.aeval_C,
      Algebra.algebraMap_self_apply, Fin.insertNth_apply_same]
    ring

private theorem originalPointTwist_untwist (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointTwist C E σ k).comp (originalPointUntwist C E σ k) =
      AlgHom.id ℂ (MvPolynomial (Fin (C.dimension+1)) ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply MvPolynomial.algHom_ext
  intro v
  refine Fin.succAboveCases (originalPointChart C E σ k) ?_ (fun r => ?_) v
  · simp [originalPointUntwist, originalPointTwist, originalPointEquations]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, originalPointTwist,
      originalPointUntwist, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove,
      originalPointEquations, map_add, map_mul, MvPolynomial.aeval_C,
      Algebra.algebraMap_self_apply, Fin.insertNth_apply_same]
    ring

private def originalPointCoordinateEquiv (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ ≃ₐ[ℂ]
      MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  AlgEquiv.ofAlgHom (originalPointUntwist C E σ k) (originalPointTwist C E σ k)
    (originalPointUntwist_twist C E σ k) (originalPointTwist_untwist C E σ k)

private theorem originalPointCoordinateEquiv_equation (k : J) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCoordinateEquiv C E σ k (originalPointEquations C E σ k r) =
      MvPolynomial.X ((originalPointChart C E σ k).succAbove r) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change originalPointUntwist C E σ k (originalPointEquations C E σ k r) = _
  simp [originalPointUntwist, originalPointEquations]

/-- Successive coordinate regularity for the actual omitted-i order.
Only the existing monomial-ideal membership criterion is used. -/
private theorem originalPointVariables_regular (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n (hn : n ≤ C.dimension),
    RegularEquationFamily n (fun r : Fin n =>
      (MvPolynomial.X ((originalPointChart C E σ k).succAbove
        ⟨r.val, lt_of_lt_of_le r.isLt hn⟩) :
        MvPolynomial (Fin (C.dimension+1)) ℂ)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero => intro hn; trivial
  | succ n ih =>
    intro hn
    refine ⟨?_, ?_⟩
    · simpa using ih (Nat.le_of_succ_le hn)
    · let v : Fin n → Fin (C.dimension+1) := fun r =>
        (originalPointChart C E σ k).succAbove
          ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hn)⟩
      let x : Fin (C.dimension+1) :=
        (originalPointChart C E σ k).succAbove ⟨n, hn⟩
      change ∀ b : MvPolynomial (Fin (C.dimension+1)) ℂ,
        b * MvPolynomial.X x ∈ Ideal.span (Set.range (fun r => MvPolynomial.X (v r))) →
          b ∈ Ideal.span (Set.range (fun r => MvPolynomial.X (v r)))
      have hset : Set.range (fun r => (MvPolynomial.X (v r) :
          MvPolynomial (Fin (C.dimension+1)) ℂ)) =
          MvPolynomial.X '' Set.range v := by rw [Set.image_range]; rfl
      intro b hb
      rw [hset, MvPolynomial.mem_ideal_span_X_image] at hb ⊢
      intro m hm
      have hms : m+Finsupp.single x 1 ∈ (b*MvPolynomial.X x).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X]
        exact MvPolynomial.mem_support_iff.mp hm
      obtain ⟨z, ⟨r, rfl⟩, hz⟩ := hb _ hms
      refine ⟨v r, ⟨r,rfl⟩, ?_⟩
      have hne : x ≠ v r := by
        intro h
        have he := Fin.succAbove_right_injective h
        have hv := congrArg Fin.val he
        dsimp only [x, v] at hv
        omega
      simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero] using hz

/-- The actual linear equations, not an assumed regular point presentation. -/
private theorem originalPointEquations_regular (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RegularEquationFamily C.dimension (originalPointEquations C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hpref : ∀ n (hn : n ≤ C.dimension),
      RegularEquationFamily n (fun r : Fin n =>
        originalPointEquations C E σ k ⟨r.val, lt_of_lt_of_le r.isLt hn⟩) := by
    intro n
    induction n with
    | zero => intro hn; trivial
    | succ n ih =>
      intro hn
      refine ⟨?_, ?_⟩
      · simpa using ih (Nat.le_of_succ_le hn)
      · let e := (originalPointCoordinateEquiv C E σ k).toRingEquiv
        let f : Fin n → MvPolynomial (Fin (C.dimension+1)) ℂ := fun r =>
          originalPointEquations C E σ k
            ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hn)⟩
        let g : Fin n → MvPolynomial (Fin (C.dimension+1)) ℂ := fun r =>
          MvPolynomial.X ((originalPointChart C E σ k).succAbove
            ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hn)⟩)
        have hmap : (Ideal.span (Set.range f)).map e.toRingHom =
            Ideal.span (Set.range g) := by
          rw [Ideal.map_span, ← Set.range_comp]
          congr 1
          funext r
          exact originalPointCoordinateEquiv_equation C E σ k _
        intro b hb
        apply (Ideal.apply_mem_of_equiv_iff (f := e)).mp
        rw [hmap]
        apply (originalPointVariables_regular C E σ k (n+1) hn).2
        have h := Ideal.mem_map_of_mem e.toRingHom hb
        rw [hmap, map_mul, originalPointCoordinateEquiv_equation] at h
        exact h
  simpa using hpref C.dimension le_rfl

private def originalPointKappaZero (k : J) (b : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension).symm
    (MvPolynomial.C (originalPointAlpha C E σ k b) *
      MvPolynomial.X (originalPointChart C E σ k) ^ originalDegree C 0)

private theorem originalPointKappaZero_degree (k : J) (b : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension
      (originalPointKappaZero C E σ k b)).IsHomogeneous (originalDegree C 0) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointKappaZero, LinearEquiv.apply_symm_apply]
  exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _

/- SOURCE ONLY. The actual first comparison cycle is in the actual homogeneous
point ideal. This is not supplied as a parameter to the comparison. -/
private def originalPointFirstPolynomial (k : J) (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ∑ b, originalPointPolynomialMatrix C σ 0 b a *
    (MvPolynomial.C (originalPointAlpha C E σ k b) *
      MvPolynomial.X (originalPointChart C E σ k) ^ originalDegree C 0)

private theorem originalPointFirstPolynomial_homogeneous (k : J)
    (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointFirstPolynomial C E σ k a).IsHomogeneous (originalDegree C 1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointFirstPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro b hb
  by_cases hd : originalDegree C 0 ≤ originalDegree C 1
  · have hD : (originalPointPolynomialMatrix C σ 0 b a).IsHomogeneous
        (originalDegree C 1 - originalDegree C 0) := by
      intro m hm
      rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
      have he := originalPointPolynomialMatrix_degree C σ 0 b a m
        (MvPolynomial.mem_support_iff.mpr hm)
      exact_mod_cast (show (∑ v, (m v : ℤ)) =
        ((originalDegree C 1-originalDegree C 0 : ℕ) : ℤ) by omega)
    convert hD.mul
      (MvPolynomial.isHomogeneous_C_mul_X_pow
        (originalPointAlpha C E σ k b) (originalPointChart C E σ k)
        (originalDegree C 0)) using 1
    omega
  · have hz : originalPointPolynomialMatrix C σ 0 b a = 0 := by
      ext m
      by_contra hm
      have he := originalPointPolynomialMatrix_degree C σ 0 b a m
        (MvPolynomial.mem_support_iff.mpr hm)
      have hpos : 0 ≤ ∑ v, (m v : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
      omega
    rw [hz, zero_mul]
    exact MvPolynomial.isHomogeneous_zero _

private theorem originalPointFirstPolynomial_eval (k : J)
    (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
      (originalPointFirstPolynomial C E σ k a) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simpa only [originalPointFirstPolynomial, map_sum, map_mul,
    MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    originalPointHomogeneousCoordinates, Fin.insertNth_apply_same,
    one_pow, mul_one] using originalPointAlpha_polynomial_relation C E σ k a

/-- Homogeneous ideal membership is proved in the ACTUAL quotient. The
argument only substitutes q(X_r)=a_r q(X_i), and uses the actual degree d1
and actual evaluated augmentation-zero relation. -/
private theorem originalPointFirstPolynomial_mem (k : J)
    (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointFirstPolynomial C E σ k a ∈
      Ideal.span (Set.range (originalPointEquations C E σ k)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let I := Ideal.span (Set.range (originalPointEquations C E σ k))
  let q := Ideal.Quotient.mk I
  let i := originalPointChart C E σ k
  let ξ := originalPointHomogeneousCoordinates C E σ k
  let p := originalPointFirstPolynomial C E σ k a
  have hX (v : Fin (C.dimension+1)) :
      q (MvPolynomial.X v) = q (MvPolynomial.C (ξ v)) * q (MvPolynomial.X i) := by
    refine Fin.succAboveCases i ?_ (fun r => ?_) v
    · simp [ξ, originalPointHomogeneousCoordinates, i]
    · have hF : q (originalPointEquations C E σ k r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r,rfl⟩)
      rw [originalPointEquations, map_sub, map_mul, sub_eq_zero] at hF
      simpa [ξ, originalPointHomogeneousCoordinates, i] using hF
  have hη : q = MvPolynomial.eval₂Hom (q.comp MvPolynomial.C)
      (fun v => q (MvPolynomial.X v)) := by
    apply MvPolynomial.ringHom_ext <;> intro v <;> simp
  have hp : q p = q (MvPolynomial.C (MvPolynomial.eval ξ p)) *
      q (MvPolynomial.X i) ^ originalDegree C 1 := by
    conv_lhs => rw [hη]
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval_eq',
      map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hd : ∑ v, m v = originalDegree C 1 := by
      have ht := originalPointFirstPolynomial_homogeneous C E σ k a
        (MvPolynomial.mem_support_iff.mp hm)
      rwa [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at ht
    simp only [RingHom.comp_apply, hX, mul_pow, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum, hd, map_mul, map_prod, map_pow]
    ring
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [hp, originalPointFirstPolynomial_eval, map_zero, map_zero, zero_mul]

/-- The retained homogeneous lifting starts from the actual κ0 and actual
zero under the SAME homogeneous point augmentation. -/
private theorem originalPointKappaZero_augmentation (k : J)
    (a : Fin (originalRank C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationAugmentation (originalPointEquations C E σ k)
      (∑ b, originalPointPolynomialMatrix C σ 0 b a •
        originalPointKappaZero C E σ k b) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (Ideal.Quotient.mk (Ideal.span (Set.range (originalPointEquations C E σ k))))
    ((equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension)
      (∑ b, originalPointPolynomialMatrix C σ 0 b a •
        originalPointKappaZero C E σ k b)) = 0
  simp only [map_sum, map_smul, originalPointKappaZero,
    LinearEquiv.apply_symm_apply, smul_eq_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (originalPointFirstPolynomial_mem C E σ k a)

/- SOURCE ONLY. Reuse the retained recursive lift with ALL input proofs
instantiated by the original data above. These macros only name the retained
private definitions; no mathematical assumptions are introduced. -/
local macro "pointProjection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.coeffProjection)
local macro "pointTermProjection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection)
local macro "pointEquationDegree%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointEquations_degree)
local macro "pointZeroDegree%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointZeroColumn_degree)
local macro "pointKappaColumn%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointKappaColumn)
local macro "pointKappaChain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointKappaColumn_chain)
local macro "pointKappaDegree%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointKappaColumn_degree)

private theorem originalPointEquations_projected (k : J) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% 1 (originalPointEquations C E σ k r) =
      originalPointEquations C E σ k r :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointEquationDegree% C.dimension (originalPointChart C E σ k)
    (originalPointCoordinates C E σ k) r

private theorem originalPointPolynomialMatrix_projected (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% ((originalDegree C (n+1) : ℤ)-originalDegree C n)
      (originalPointPolynomialMatrix C σ n b a) =
      originalPointPolynomialMatrix C σ n b a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext m
  change (if (∑ v, (m v : ℤ)) =
      (originalDegree C (n+1) : ℤ)-originalDegree C n
    then MvPolynomial.coeff m (originalPointPolynomialMatrix C σ n b a) else 0) = _
  by_cases hm : MvPolynomial.coeff m (originalPointPolynomialMatrix C σ n b a)=0
  · simp [hm]
  · rw [if_pos (originalPointPolynomialMatrix_degree C σ n b a m
      (MvPolynomial.mem_support_iff.mpr hm))]

private theorem originalPointKappaZero_projected (k : J)
    (b : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointTermProjection% C.dimension (originalDegree C 0 : ℤ) C.dimension 0
      (originalPointKappaZero C E σ k b) = originalPointKappaZero C E σ k b :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointZeroDegree% C.dimension (originalPointChart C E σ k)
    (originalDegree C 0) (originalPointAlpha C E σ k b)

/-- The requested particular κ. The source is the ORIGINAL arithmetic unit
S3B, extended coefficientwise by σ; the target is the actual ordered linear
point equation complex. Every argument, including alpha and augmentation,
has a body above. Homogeneous lift choices depend on exactness only. -/
private def originalPointKappaColumn (k : J) (n : ℕ)
    (a : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointKappaColumn% C.dimension (originalPointEquations C E σ k)
    (originalPointEquations_regular C E σ k)
    (originalPointEquations_projected C E σ k)
    (originalRank C) (originalDegree C) (originalPointPolynomialMatrix C σ)
    (originalPointPolynomialMatrix_squared C σ)
    (originalPointPolynomialMatrix_projected C σ)
    (originalPointKappaZero C E σ k) (originalPointKappaZero_projected C E σ k)
    (originalPointKappaZero_augmentation C E σ k) n a

private theorem originalPointKappaColumn_zero (k : J)
    (a : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointKappaColumn C E σ k 0 a = originalPointKappaZero C E σ k a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

/-- Strict ORIGINAL differential equation, not a homotopy-normalized map. -/
private theorem originalPointKappaColumn_chain (k : J) (n : ℕ)
    (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) n
      (originalPointKappaColumn C E σ k (n+1) a) =
      ∑ b, originalPointPolynomialMatrix C σ n b a •
        originalPointKappaColumn C E σ k n b :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointKappaChain% C.dimension (originalPointEquations C E σ k)
    (originalPointEquations_regular C E σ k)
    (originalPointEquations_projected C E σ k)
    (originalRank C) (originalDegree C) (originalPointPolynomialMatrix C σ)
    (originalPointPolynomialMatrix_squared C σ)
    (originalPointPolynomialMatrix_projected C σ)
    (originalPointKappaZero C E σ k) (originalPointKappaZero_projected C E σ k)
    (originalPointKappaZero_augmentation C E σ k) n a

/-- κ_n has exact polynomial degree d_n-n. Negative components are ZERO by
the retained integer projection; no exponent is truncated silently. -/
private theorem originalPointKappaColumn_degree (k : J) (n : ℕ)
    (a : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointTermProjection% C.dimension ((originalDegree C n : ℤ)-n)
      C.dimension n (originalPointKappaColumn C E σ k n a) =
      originalPointKappaColumn C E σ k n a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointKappaDegree% C.dimension (originalPointEquations C E σ k)
    (originalPointEquations_regular C E σ k)
    (originalPointEquations_projected C E σ k)
    (originalRank C) (originalDegree C) (originalPointPolynomialMatrix C σ)
    (originalPointPolynomialMatrix_squared C σ)
    (originalPointPolynomialMatrix_projected C σ)
    (originalPointKappaZero C E σ k) (originalPointKappaZero_projected C E σ k)
    (originalPointKappaZero_augmentation C E σ k) n a

/-! The ACTUAL Cartier common resolution and its composite with the already
fixed point comparison. This continuation is source-only. It uses the same
arithmetic S3B unit P, the same point, and the genuine common right map of
I_E -> O; no separately chosen resolution of the unit occurs. -/
local notation "GI" => arithmeticSerrePushforward C₀ (immersionIdealSheaf E.ι) E.cartier
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)
local instance originalPointIdeal_finitePresentation : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C (immersionIdealSheaf E.ι) E.cartier

private abbrev originalCommonRank (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (commonTwistPresentation (𝓞 K) C.dimension GI GX ιI n).rank
private abbrev originalCommonDegree (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (commonTwistPresentation (𝓞 K) C.dimension GI GX ιI n).degree
private abbrev originalCommonDifferential (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  commonTwistDifferential (𝓞 K) C.dimension GI GX ιI n
private abbrev originalCommonRight (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (commonTwistStage (𝓞 K) C.dimension GI GX ιI n).rightTermMap

/-- Same coefficient extraction as above, now used for the actual common
right map and common differential. The nonnegative exponent condition is
proved by the existing twistSumMat_poly, not assumed on new entries. -/
private def originalPointTwistPolynomial {r s : ℕ} {d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)))
    (b : Fin s) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K))
    (Finsupp.comapDomain (ArithCoh.PNCoh.expHom C.dimension)
      (twistSumMat (𝓞 K) C.dimension u b a)
      ArithCoh.PNCoh.expHom_injective.injOn)

private theorem originalPointTwistPolynomial_laurent {r s : ℕ} {d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)))
    (b : Fin s) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPolynomialEmbedding C (originalPointTwistPolynomial C σ u b a) =
      originalPointLaurentScalarMap C σ
        (toLaurentAlg (twistSumMat (𝓞 K) C.dimension u b a)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hp : ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension
      (Finsupp.comapDomain (ArithCoh.PNCoh.expHom C.dimension)
        (twistSumMat (𝓞 K) C.dimension u b a)
        ArithCoh.PNCoh.expHom_injective.injOn) =
      toLaurentAlg (twistSumMat (𝓞 K) C.dimension u b a) := by
    apply Finsupp.mapDomain_comapDomain (ArithCoh.PNCoh.expHom C.dimension)
      ArithCoh.PNCoh.expHom_injective
    intro α hα
    have hpos := (twistSumMat_poly
      (by have h := C.codimension_add_one; omega) u b a α hα).1
    refine ⟨Finsupp.equivFunOnFinite.symm (fun v => (α v).toNat), ?_⟩
    ext v
    exact Int.toNat_of_nonneg (hpos v)
  rw [← hp]
  ext α
  simp [originalPointTwistPolynomial, originalPointPolynomialEmbedding,
    ArithCoh.PNCoh.polyToL, originalPointLaurentScalarMap,
    Finsupp.mapDomain, AddMonoidAlgebra.mapRangeRingHom]

private theorem originalPointTwistPolynomial_projected {r s : ℕ} {d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)))
    (b : Fin s) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% ((d : ℤ)-e) (originalPointTwistPolynomial C σ u b a) =
      originalPointTwistPolynomial C σ u b a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext m
  change (if (∑ v, (m v : ℤ)) = (d : ℤ)-e then _ else 0) = _
  by_cases hz : (σ.comp (algebraMap (𝓞 K) K))
      ((twistSumMat (𝓞 K) C.dimension u b a) (ArithCoh.PNCoh.expHom C.dimension m)) = 0
  · simp only [hz, ite_self]
  · have hn : (twistSumMat (𝓞 K) C.dimension u b a)
        (ArithCoh.PNCoh.expHom C.dimension m) ≠ 0 := by
      intro h; exact hz (by rw [h, map_zero])
    have hd := (twistSumMat_poly
      (by have h := C.codimension_add_one; omega) u b a _
      (Finsupp.mem_support_iff.mpr hn)).2
    change (∑ v, (m v : ℤ)) = -(e : ℤ) - -(d : ℤ) at hd
    rw [if_pos (by linarith)]

private def originalCommonPolynomialMatrix (n : ℕ)
    (b : Fin (originalCommonRank C E n)) (a : Fin (originalCommonRank C E (n+1))) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTwistPolynomial C σ (originalCommonDifferential C E n) b a
private def originalCommonRightPolynomial (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalCommonRank C E n)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTwistPolynomial C σ (originalCommonRight C E n) b a

private theorem originalCommonPolynomialMatrix_projected (n : ℕ)
    (b : Fin (originalCommonRank C E n)) (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% ((originalCommonDegree C E (n+1) : ℤ)-originalCommonDegree C E n)
      (originalCommonPolynomialMatrix C E σ n b a) =
      originalCommonPolynomialMatrix C E σ n b a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTwistPolynomial_projected C σ (originalCommonDifferential C E n) b a

private theorem originalCommonRightPolynomial_projected (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% ((originalCommonDegree C E n : ℤ)-originalDegree C n)
      (originalCommonRightPolynomial C E σ n b a) =
      originalCommonRightPolynomial C E σ n b a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTwistPolynomial_projected C σ (originalCommonRight C E n) b a

private theorem originalCommonPolynomialMatrix_squared (n : ℕ)
    (b : Fin (originalCommonRank C E n)) (a : Fin (originalCommonRank C E (n+2))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t, originalCommonPolynomialMatrix C E σ n b t *
      originalCommonPolynomialMatrix C E σ (n+1) t a) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply originalPointPolynomialEmbedding_injective C
  simp only [map_sum, map_mul, map_zero, originalCommonPolynomialMatrix,
    originalPointTwistPolynomial_laurent]
  rw [← map_mul, ← map_sum]
  rw [twistSumMat_mul_eq_zero (originalCommonDifferential C E (n+1))
    (originalCommonDifferential C E n)
    (commonTwistDifferential_comp (𝓞 K) C.dimension GI GX ιI n) b a, map_zero]

private theorem originalCommonRightPolynomial_chain (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t, originalCommonRightPolynomial C E σ n b t *
        originalCommonPolynomialMatrix C E σ n t a) =
      ∑ t, originalPointPolynomialMatrix C σ n b t *
        originalCommonRightPolynomial C E σ (n+1) t a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply originalPointPolynomialEmbedding_injective C
  simp only [map_sum, map_mul, originalCommonRightPolynomial,
    originalCommonPolynomialMatrix, originalPointTwistPolynomial_laurent,
    originalPointPolynomialMatrix_laurent]
  have hm (t : Fin (originalRank C (n+1))) :
      toLaurentAlg ((originalPointPolyData C σ).mat (-(n : ℤ)) b t) =
      originalPointLaurentScalarMap C σ
        (toLaurentAlg (twistSumMat (𝓞 K) C.dimension
          (s3bTwistDifferential (𝓞 K) C.dimension GX n) b t)) := by
    congr 1
    exact s3bMat_nat (𝓞 K) C.dimension GX n rfl b t b.isLt t.isLt
  simp_rw [hm, ← map_mul]
  rw [← map_sum, ← map_sum]
  exact congrArg (originalPointLaurentScalarMap C σ)
    (twistSumMat_square (originalCommonDifferential C E n)
      (originalCommonRight C E n) (originalCommonRight C E (n+1))
      (s3bTwistDifferential (𝓞 K) C.dimension GX n)
      (commonTwist_right_chain (𝓞 K) C.dimension GI GX ιI n) b a)

/-- The composite κ r on its ACTUAL common basis. These are not freely
specified cycles. Both matrices and κ are fixed by the original data. -/
private def originalPointCartierComposite (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ∑ b, originalCommonRightPolynomial C E σ n b a • originalPointKappaColumn C E σ k n b

private theorem originalPointCartierComposite_chain (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) n
      (originalPointCartierComposite C E σ k (n+1) a) =
      ∑ b, originalCommonPolynomialMatrix C E σ n b a •
        originalPointCartierComposite C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointCartierComposite, map_sum, map_smul,
    originalPointKappaColumn_chain, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    (∑ b, ∑ t, (originalCommonRightPolynomial C E σ (n+1) t a *
        originalPointPolynomialMatrix C σ n b t) • originalPointKappaColumn C E σ k n b) =
      ∑ b, (∑ t, originalPointPolynomialMatrix C σ n b t *
        originalCommonRightPolynomial C E σ (n+1) t a) • originalPointKappaColumn C E σ k n b := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [mul_comm]
    _ = ∑ b, (∑ t, originalCommonRightPolynomial C E σ n b t *
        originalCommonPolynomialMatrix C E σ n t a) • originalPointKappaColumn C E σ k n b := by
      simp_rw [originalCommonRightPolynomial_chain]
    _ = _ := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro b hb
      rw [mul_comm]

local macro "pointProjectionSmul%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection_smul)
local macro "pointProjectionSum%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection_sum)

private theorem originalPointCartierComposite_degree (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointTermProjection% C.dimension ((originalCommonDegree C E n : ℤ)-n)
      C.dimension n (originalPointCartierComposite C E σ k n a) =
      originalPointCartierComposite C E σ k n a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointCartierComposite
  rw [pointProjectionSum%]
  apply Finset.sum_congr rfl
  intro b hb
  rw [pointProjectionSmul% C.dimension _
    ((originalCommonDegree C E n : ℤ)-originalDegree C n) _
    (originalCommonRightPolynomial_projected C E σ n b a)]
  have hd : ((originalCommonDegree C E n : ℤ)-n) -
      ((originalCommonDegree C E n : ℤ)-originalDegree C n) =
      (originalDegree C n : ℤ)-n := by ring
  rw [hd, originalPointKappaColumn_degree]

/-- The SAME point factors through the actual arithmetic Cartier support. -/
private def originalPointOnCartier (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Spec (CommRingCat.of ℂ) ⟶ E.D :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  primeHorizontalComplexPoint K (primeHorizontalGenericField C₀ E) k ≫
    (primeHorizontalOriginalComplexAffineIso C₀ E σ).inv ≫
      pullback.snd (complexEmbeddingMap K σ)
        (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
          pullback.snd (genericBaseMap K) (E.ι ≫ C.f)

private theorem originalPointOnCartier_comp (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointOnCartier C E σ k ≫ E.ι = originalPointArithmetic C E σ k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointOnCartier, originalPointArithmetic, originalPoint,
    primeHorizontalOriginalPoint, Category.assoc,
    primeHorizontalOriginalComplexInclusion_arithmetic]

/-- This is the actual zero augmentation of κr, at the geometric scalar
level. It uses the ideal kernel condition, not a vanishing hypothesis. -/
private theorem originalPointScalar_ideal_zero (k : J)
    (v : Γ(immersionIdealSheaf E.ι,
      C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointScalar C E σ k ((immersionIdealInclusion E.ι).app _ v) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let U := C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)
  have hv : E.ι.app U ((immersionIdealInclusion E.ι).app U v) = 0 := by
    exact congrArg (fun f => f.app U v) (immersionIdealInclusion_comp E.ι)
  have hU : ⊤ ≤ (originalPointOnCartier C E σ k) ⁻¹ᵁ (E.ι ⁻¹ᵁ U) := by
    simpa only [← Scheme.Hom.comp_preimage, originalPointOnCartier_comp] using
      originalPointArithmetic_mem C E σ k
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((originalPointArithmetic C E σ k).appLE U ⊤ _
      ((immersionIdealInclusion E.ι).app U v)) = 0
  rw [← originalPointOnCartier_comp C E σ k, Scheme.Hom.comp_appLE]
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((originalPointOnCartier C E σ k).appLE (E.ι ⁻¹ᵁ U) ⊤ hU
      (E.ι.app U ((immersionIdealInclusion E.ι).app U v))) = 0
  rw [hv, map_zero, map_zero]

private def originalPointTwistFrame (k : J) (r d : ℕ) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)),
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (twistSumι (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) a).app _
    (chartFrame (-(d : ℤ)) (originalPointChart C E σ k))

private def originalPointTwistCoefficient (k : J) {r s d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)))
    (b : Fin s) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(space (𝓞 K) C.dimension,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  twistCoord (-(e : ℤ)) (originalPointChart C E σ k) le_rfl
    ((twistSumπ (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)) b).app _
      (u.app _ (originalPointTwistFrame C E σ k r d a)))

private theorem originalPointTwist_frame (k : J) {r s d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ))) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    u.app _ (originalPointTwistFrame C E σ k r d a) =
      ∑ b, originalPointTwistCoefficient C E σ k u b a •
        originalPointTwistFrame C E σ k s e b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [twistSum_app_decomp (fun _ : Fin s => -(e : ℤ))]
  apply Finset.sum_congr rfl
  intro b hb
  have hframe : (twistSumπ (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)) b).app _
      (u.app _ (originalPointTwistFrame C E σ k r d a)) =
      originalPointTwistCoefficient C E σ k u b a •
        chartFrame (-(e : ℤ)) (originalPointChart C E σ k) := by
    apply (twistCoord (-(e : ℤ)) (originalPointChart C E σ k) le_rfl).injective
    simp only [map_smul, chartFrame, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  rw [hframe, Scheme.Modules.Hom.app_smul]
  rfl

/-- Exact coefficient readback for the ACTUAL common map. This is the same
localization argument already used for the original S3B differential. -/
private theorem originalPointTwistPolynomial_evaluation (k : J) {r s d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)))
    (b : Fin s) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
      (originalPointTwistPolynomial C σ u b a) =
      originalPointScalar C E σ k
        ((C.embedding.app (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)))
          (originalPointTwistCoefficient C E σ k u b a)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let p : MvPolynomial (Fin (C.dimension+1)) (𝓞 K) :=
    Finsupp.comapDomain (ArithCoh.PNCoh.expHom C.dimension)
      (twistSumMat (𝓞 K) C.dimension u b a) ArithCoh.PNCoh.expHom_injective.injOn
  have hp : ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension p =
      toLaurentAlg (twistSumMat (𝓞 K) C.dimension u b a) := by
    apply Finsupp.mapDomain_comapDomain (ArithCoh.PNCoh.expHom C.dimension)
      ArithCoh.PNCoh.expHom_injective
    intro α hα
    have hpos := (twistSumMat_poly
      (by have h := C.codimension_add_one; omega) u b a α hα).1
    refine ⟨Finsupp.equivFunOnFinite.symm (fun v => (α v).toNat), ?_⟩
    ext v
    exact Int.toNat_of_nonneg (hpos v)
  let uX : (Localization.Away (MvPolynomial.X i :
      MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ :=
    ArithCoh.PN.frameUnit (show (MvPolynomial.X i :
      MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) = MvPolynomial.X i * 1 by simp)
  have hloc : ArithCoh.PN.secToLoc (coordinate_mem (𝓞 K) C.dimension i) one_pos
      (originalPointTwistCoefficient C E σ k u b a) *
      ((uX ^ ((d : ℤ)-e) : (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ) :
        Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (C.dimension+1)) (𝓞 K))) =
      algebraMap _ _ p := by
    have hs : chartSigma (twistSumEntry (𝓞 K) C.dimension u b a) i =
        ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension p := by
      rw [chartSigma_eq _ i 0]
      exact hp.symm
    apply (show Function.Injective
      (show Localization.Away (MvPolynomial.X i :
          MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) →+* LR (𝓞 K) C.dimension from
        by simpa only [Xprod, Finset.prod_singleton] using
          (ArithCoh.PNCoh.ell (R := 𝓞 K) ({i} : Finset (Fin (C.dimension+1))))) from
      by simpa only [Xprod, Finset.prod_singleton] using
        (ArithCoh.PNCoh.ell_injective (R := 𝓞 K) ({i} : Finset (Fin (C.dimension+1)))))
    simpa [chartSigma, Λ_apply, sectionEquiv_val, frameN, Xprod, stdInter,
      chartQuot, LinearEquiv.apply_symm_apply, twistRes_twistRes, twistRes_refl,
      twistSumEntry, originalPointTwistCoefficient, originalPointTwistFrame,
      modules_comp_app, i, uX, ArithCoh.PNCoh.ell_algebraMap] using hs
  let η := projectiveDehomLift (𝓞 K) C.dimension i
  have hu : Units.map η.toMonoidHom uX = 1 := by
    apply Units.ext
    change η (algebraMap _ _ (MvPolynomial.X i)) = 1
    simp [η, projectiveDehomLift, IsLocalization.Away.lift_eq]
  have hz : η ((uX ^ ((d : ℤ)-e) :
      (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ) :
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (C.dimension+1)) (𝓞 K))) = 1 := by
    change ((Units.map η.toMonoidHom (uX ^ _)) : DehomogeneousPolynomial (𝓞 K) C.dimension i) = 1
    rw [map_zpow, hu, one_zpow]
    rfl
  have hdehom := congrArg η hloc
  rw [map_mul, hz, mul_one] at hdehom
  have hd : projectiveDehomogenize (𝓞 K) C.dimension i
      (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
        (coordinate_mem (𝓞 K) C.dimension i) one_pos
        (originalPointTwistCoefficient C E σ k u b a)) =
      projectiveDehomEval (𝓞 K) C.dimension i p := by
    simpa only [projectiveDehomogenize, RingHom.comp_apply, ArithCoh.PN.secToLoc,
      ArithCoh.PN.secAwayG, basicSectionRingEquiv, η, projectiveDehomLift,
      IsLocalization.Away.lift_eq] using hdehom
  change MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
      (MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K)) p) = _
  rw [← MvPolynomial.eval₂_eq_eval_map, ← originalPointDehomEval_polynomial,
    ← hd, originalPointDehomEval_section, originalPointAmbientEval_native]

/-- The actual common augmentation lands in the original ideal, so the
actual point kills it. This is the missing degree-zero relation for κr. -/
private theorem originalPointCartierComposite_evaluation_zero (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ b, MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
        (originalCommonRightPolynomial C E σ 0 b a) * originalPointAlpha C E σ k b) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have haug := congrArg
    (fun f => f.app (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      (originalPointTwistFrame C E σ k (originalCommonRank C E 0)
        (originalCommonDegree C E 0) a))
    (commonTwist_right_augmentation (𝓞 K) C.dimension GI GX ιI)
  change (resolutionπ (𝓞 K) C.dimension GX 0).app _
      ((originalCommonRight C E 0).app _
        (originalPointTwistFrame C E σ k (originalCommonRank C E 0)
          (originalCommonDegree C E 0) a)) =
    (immersionIdealInclusion E.ι).app _
      ((commonTwistAugmentation (𝓞 K) C.dimension GI GX ιI).app _
        (originalPointTwistFrame C E σ k (originalCommonRank C E 0)
          (originalCommonDegree C E 0) a)) at haug
  rw [originalPointTwist_frame] at haug
  simp only [map_sum, Scheme.Modules.Hom.app_smul] at haug
  have heval := congrArg (originalPointScalar C E σ k) haug
  rw [originalPointScalar_ideal_zero] at heval
  simpa only [map_sum, map_mul, originalCommonRightPolynomial,
    originalPointTwistPolynomial_evaluation, originalPointAlpha,
    originalAugmentationFrame, originalResolutionFrame, originalPointTwistFrame] using heval

local macro "pointProjectionSub%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection_neg)
local macro "pointProjectionAdd%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection_add)
local macro "pointHomogeneousPreimage%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointHomogeneousPreimage)
local macro "pointHomogeneousAugmentationPreimage%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointHomogeneousAugmentationPreimage)

private theorem originalPointZeroProjection (d : ℤ) (n : ℕ)
    (x : EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) n 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) n
      (pointTermProjection% C.dimension d n 0 x) =
    pointProjection% d (equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) n x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction n with
  | zero => rfl
  | succ n ih => exact ih x

private def originalPointCartierPolynomial (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (C.dimension+1)) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension
    (originalPointCartierComposite C E σ k 0 a)

private theorem originalPointCartierPolynomial_formula (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCartierPolynomial C E σ k a =
      ∑ b, originalCommonRightPolynomial C E σ 0 b a *
        (MvPolynomial.C (originalPointAlpha C E σ k b) *
          MvPolynomial.X (originalPointChart C E σ k) ^ originalDegree C 0) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointCartierPolynomial, originalPointCartierComposite,
    originalPointKappaColumn_zero, originalPointKappaZero,
    map_sum, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul]

private theorem originalPointCartierPolynomial_projected (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% (originalCommonDegree C E 0 : ℤ)
      (originalPointCartierPolynomial C E σ k a) =
      originalPointCartierPolynomial C E σ k a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (equationZeroEquiv (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension)
    (originalPointCartierComposite_degree C E σ k 0 a)
  simpa only [Nat.cast_zero, sub_zero, originalPointZeroProjection,
    originalPointCartierPolynomial] using h

private theorem originalPointCartierPolynomial_eval (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial.eval (originalPointHomogeneousCoordinates C E σ k)
      (originalPointCartierPolynomial C E σ k a) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointCartierPolynomial_formula]
  simpa only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    originalPointHomogeneousCoordinates, Fin.insertNth_apply_same, one_pow, mul_one]
    using originalPointCartierComposite_evaluation_zero C E σ k a

private theorem originalPointCartierPolynomial_mem (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCartierPolynomial C E σ k a ∈
      Ideal.span (Set.range (originalPointEquations C E σ k)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let I := Ideal.span (Set.range (originalPointEquations C E σ k))
  let q := Ideal.Quotient.mk I
  let i := originalPointChart C E σ k
  let ξ := originalPointHomogeneousCoordinates C E σ k
  let p := originalPointCartierPolynomial C E σ k a
  have hX (v : Fin (C.dimension+1)) :
      q (MvPolynomial.X v) = q (MvPolynomial.C (ξ v)) * q (MvPolynomial.X i) := by
    refine Fin.succAboveCases i ?_ (fun r => ?_) v
    · simp [ξ, originalPointHomogeneousCoordinates, i]
    · have hF : q (originalPointEquations C E σ k r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r,rfl⟩)
      rw [originalPointEquations, map_sub, map_mul, sub_eq_zero] at hF
      simpa [ξ, originalPointHomogeneousCoordinates, i] using hF
  have hη : q = MvPolynomial.eval₂Hom (q.comp MvPolynomial.C)
      (fun v => q (MvPolynomial.X v)) := by
    apply MvPolynomial.ringHom_ext <;> intro v <;> simp
  have hp : q p = q (MvPolynomial.C (MvPolynomial.eval ξ p)) *
      q (MvPolynomial.X i) ^ originalCommonDegree C E 0 := by
    conv_lhs => rw [hη]
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hpdegree := congrArg (MvPolynomial.coeff m)
      (originalPointCartierPolynomial_projected C E σ k a)
    change (if (∑ v, (m v : ℤ)) = (originalCommonDegree C E 0 : ℤ)
      then MvPolynomial.coeff m p else 0) = MvPolynomial.coeff m p at hpdegree
    have hdZ : (∑ v, (m v : ℤ)) = (originalCommonDegree C E 0 : ℤ) := by
      by_contra hn
      rw [if_neg hn] at hpdegree
      exact (MvPolynomial.mem_support_iff.mp hm) hpdegree.symm
    have hd : ∑ v, m v = originalCommonDegree C E 0 := by exact_mod_cast hdZ
    simp only [RingHom.comp_apply, hX, mul_pow, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum, hd, map_mul, map_prod, map_pow]
    ring
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [hp, originalPointCartierPolynomial_eval, map_zero, map_zero, zero_mul]

/-- Literal homogeneous point augmentation of κr is zero. -/
private theorem originalPointCartierComposite_augmentation (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationAugmentation (originalPointEquations C E σ k)
      (originalPointCartierComposite C E σ k 0 a) = 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Ideal.Quotient.eq_zero_iff_mem.mpr (originalPointCartierPolynomial_mem C E σ k a)

private def originalPointCartierHZero (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Classical.choose (pointHomogeneousAugmentationPreimage% C.dimension
    (originalPointEquations C E σ k) (originalPointEquations_projected C E σ k)
    ((originalCommonDegree C E 0 : ℤ)-1)
    (originalPointCartierComposite C E σ k 0 a)
    (originalPointCartierComposite_augmentation C E σ k a)
    (by simpa using originalPointCartierComposite_degree C E σ k 0 a))

private theorem originalPointCartierHZero_spec (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) 0
      (originalPointCartierHZero C E σ k a) = originalPointCartierComposite C E σ k 0 a ∧
    pointTermProjection% C.dimension ((originalCommonDegree C E 0 : ℤ)-1)
      C.dimension 1 (originalPointCartierHZero C E σ k a) = originalPointCartierHZero C E σ k a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Classical.choose_spec (pointHomogeneousAugmentationPreimage% C.dimension
    (originalPointEquations C E σ k) (originalPointEquations_projected C E σ k)
    ((originalCommonDegree C E 0 : ℤ)-1)
    (originalPointCartierComposite C E σ k 0 a)
    (originalPointCartierComposite_augmentation C E σ k a)
    (by simpa using originalPointCartierComposite_degree C E σ k 0 a))

private structure OriginalPointCartierNullStage (k : J) (n : ℕ) where
  previous : Fin (originalCommonRank C E n) →
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension (n+1)
  current : Fin (originalCommonRank C E (n+1)) →
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension (n+2)
  previous_degree : ∀ b, pointTermProjection% C.dimension
    ((originalCommonDegree C E n : ℤ)-(n+1)) C.dimension (n+1) (previous b) = previous b
  current_degree : ∀ a, pointTermProjection% C.dimension
    ((originalCommonDegree C E (n+1) : ℤ)-(n+2)) C.dimension (n+2) (current a) = current a
  square : ∀ a, equationDifferential (originalPointEquations C E σ k) (n+1) (current a) =
    originalPointCartierComposite C E σ k (n+1) a -
      ∑ b, originalCommonPolynomialMatrix C E σ n b a • previous b

private def originalPointCartierNextCycle (k : J) (n : ℕ)
    (T : OriginalPointCartierNullStage C E σ k n)
    (a : Fin (originalCommonRank C E (n+2))) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointCartierComposite C E σ k (n+2) a -
    ∑ b, originalCommonPolynomialMatrix C E σ (n+1) b a • T.current b

private theorem originalPointCartierNextCycle_closed (k : J) (n : ℕ)
    (T : OriginalPointCartierNullStage C E σ k n)
    (a : Fin (originalCommonRank C E (n+2))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) (n+1)
      (originalPointCartierNextCycle C E σ k n T a) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointCartierNextCycle, map_sub, map_sum, map_smul,
    originalPointCartierComposite_chain, T.square, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul]
  simp only [sub_sub, sub_self, zero_add]
  rw [Finset.sum_comm]
  calc
    (∑ b, ∑ t, (originalCommonPolynomialMatrix C E σ (n+1) t a *
        originalCommonPolynomialMatrix C E σ n b t) • T.previous b) =
      ∑ b, (∑ t, originalCommonPolynomialMatrix C E σ n b t *
        originalCommonPolynomialMatrix C E σ (n+1) t a) • T.previous b := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [mul_comm]
    _ = 0 := by simp only [originalCommonPolynomialMatrix_squared, zero_smul, Finset.sum_const_zero]

private theorem originalPointCartierNextCycle_degree (k : J) (n : ℕ)
    (T : OriginalPointCartierNullStage C E σ k n)
    (a : Fin (originalCommonRank C E (n+2))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointTermProjection% C.dimension (((originalCommonDegree C E (n+2) : ℤ)-(n+3))+1)
      C.dimension (n+2) (originalPointCartierNextCycle C E σ k n T a) =
      originalPointCartierNextCycle C E σ k n T a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointCartierNextCycle
  simp only [sub_eq_add_neg, pointProjectionAdd%, pointProjectionSub%]
  congr 1
  · convert originalPointCartierComposite_degree C E σ k (n+2) a using 1 <;> push_cast <;> ring
  · congr 1
    rw [pointProjectionSum%]
    apply Finset.sum_congr rfl
    intro b hb
    rw [pointProjectionSmul% C.dimension _
      ((originalCommonDegree C E (n+2) : ℤ)-originalCommonDegree C E (n+1)) _
      (originalCommonPolynomialMatrix_projected C E σ (n+1) b a)]
    have hd : (((originalCommonDegree C E (n+2) : ℤ)-(n+3))+1) -
        ((originalCommonDegree C E (n+2) : ℤ)-originalCommonDegree C E (n+1)) =
        (originalCommonDegree C E (n+1) : ℤ)-(n+2) := by push_cast; ring
    rw [hd, T.current_degree]

private def originalPointCartierNullNext (k : J) (n : ℕ)
    (T : OriginalPointCartierNullStage C E σ k n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    OriginalPointCartierNullStage C E σ k (n+1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let lift (a : Fin (originalCommonRank C E (n+2))) :=
    pointHomogeneousPreimage% C.dimension (originalPointEquations C E σ k)
      (originalPointEquations_regular C E σ k) (originalPointEquations_projected C E σ k)
      (n+1) ((originalCommonDegree C E (n+2) : ℤ)-(n+3))
      (originalPointCartierNextCycle C E σ k n T a)
      (originalPointCartierNextCycle_closed C E σ k n T a)
      (originalPointCartierNextCycle_degree C E σ k n T a)
  exact { previous := T.current
          current := fun a => Classical.choose (lift a)
          previous_degree := T.current_degree
          current_degree := fun a => (Classical.choose_spec (lift a)).2
          square := fun a => (Classical.choose_spec (lift a)).1 }

private def originalPointCartierNullZero (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    OriginalPointCartierNullStage C E σ k 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let z (a : Fin (originalCommonRank C E 1)) :=
    originalPointCartierComposite C E σ k 1 a -
      ∑ b, originalCommonPolynomialMatrix C E σ 0 b a • originalPointCartierHZero C E σ k b
  have hz (a) : equationDifferential (originalPointEquations C E σ k) 0 (z a) = 0 := by
    simp only [z, map_sub, map_sum, map_smul, originalPointCartierComposite_chain,
      (originalPointCartierHZero_spec C E σ k _).1, sub_self]
  have hd (a) : pointTermProjection% C.dimension
      (((originalCommonDegree C E 1 : ℤ)-2)+1) C.dimension 1 (z a) = z a := by
    simp only [z, sub_eq_add_neg, pointProjectionAdd%, pointProjectionSub%]
    congr 1
    · convert originalPointCartierComposite_degree C E σ k 1 a using 1 <;> ring
    · congr 1
      rw [pointProjectionSum%]
      apply Finset.sum_congr rfl
      intro b hb
      rw [pointProjectionSmul% C.dimension _
        ((originalCommonDegree C E 1 : ℤ)-originalCommonDegree C E 0) _
        (originalCommonPolynomialMatrix_projected C E σ 0 b a)]
      have hd : (((originalCommonDegree C E 1 : ℤ)-2)+1) -
          ((originalCommonDegree C E 1 : ℤ)-originalCommonDegree C E 0) =
          (originalCommonDegree C E 0 : ℤ)-1 := by ring
      rw [hd, (originalPointCartierHZero_spec C E σ k b).2]
  let lift (a : Fin (originalCommonRank C E 1)) :=
    pointHomogeneousPreimage% C.dimension (originalPointEquations C E σ k)
      (originalPointEquations_regular C E σ k) (originalPointEquations_projected C E σ k)
      0 ((originalCommonDegree C E 1 : ℤ)-2) (z a) (hz a) (hd a)
  exact { previous := originalPointCartierHZero C E σ k
          current := fun a => Classical.choose (lift a)
          previous_degree := fun a => (originalPointCartierHZero_spec C E σ k a).2
          current_degree := fun a => (Classical.choose_spec (lift a)).2
          square := fun a => (Classical.choose_spec (lift a)).1 }

private def originalPointCartierNullStages (k : J) :
    (n : ℕ) → OriginalPointCartierNullStage C E σ k n
  | 0 => originalPointCartierNullZero C E σ k
  | n+1 => originalPointCartierNullNext C E σ k n (originalPointCartierNullStages k n)

/-- Actual homogeneous nullhomotopy of κr, selected only from the original
zero augmentation and point-Koszul exactness. No trace value enters a choice. -/
private def originalPointCartierH (k : J) : (n : ℕ) → Fin (originalCommonRank C E n) →
    EquationTerm (MvPolynomial (Fin (C.dimension+1)) ℂ) C.dimension (n+1)
  | 0 => originalPointCartierHZero C E σ k
  | n+1 => (originalPointCartierNullStages C E σ k n).current

private theorem originalPointCartierH_zero (k : J)
    (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) 0
      (originalPointCartierH C E σ k 0 a) = originalPointCartierComposite C E σ k 0 a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointCartierHZero_spec C E σ k a).1

private theorem originalPointCartierH_succ (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) (n+1)
      (originalPointCartierH C E σ k (n+1) a) =
    originalPointCartierComposite C E σ k (n+1) a -
      ∑ b, originalCommonPolynomialMatrix C E σ n b a • originalPointCartierH C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  cases n with
  | zero => exact (originalPointCartierNullStages C E σ k 0).square a
  | succ n => exact (originalPointCartierNullStages C E σ k (n+1)).square a

private theorem originalPointCartierH_degree (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointTermProjection% C.dimension ((originalCommonDegree C E n : ℤ)-(n+1))
      C.dimension (n+1) (originalPointCartierH C E σ k n a) =
      originalPointCartierH C E σ k n a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  cases n with
  | zero => exact (originalPointCartierHZero_spec C E σ k a).2
  | succ n => exact (originalPointCartierNullStages C E σ k n).current_degree a

private abbrev originalPointCoefficientRing :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  MvPolynomial (Fin (C.dimension+1)) ℂ
private abbrev originalPointPCoefficients (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Fin (originalRank C n) → originalPointCoefficientRing C
private abbrev originalPointQCoefficients (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Fin (originalCommonRank C E n) → originalPointCoefficientRing C

private def originalPointPBoundary (n : ℕ) (p : originalPointPCoefficients C (n+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPCoefficients C n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  fun b => ∑ a, originalPointPolynomialMatrix C σ n b a * p a
private def originalPointQBoundary (n : ℕ) (q : originalPointQCoefficients C E (n+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointQCoefficients C E n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  fun b => ∑ a, originalCommonPolynomialMatrix C E σ n b a * q a
private def originalPointRightCoefficients (n : ℕ) (q : originalPointQCoefficients C E n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPCoefficients C n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  fun b => ∑ a, originalCommonRightPolynomial C E σ n b a * q a

private def originalPointKappaApply (k : J) (n : ℕ) (p : originalPointPCoefficients C n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (originalPointCoefficientRing C) C.dimension n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ∑ a, p a • originalPointKappaColumn C E σ k n a
private def originalPointHApply (k : J) (n : ℕ) (q : originalPointQCoefficients C E n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (originalPointCoefficientRing C) C.dimension (n+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ∑ a, q a • originalPointCartierH C E σ k n a

private theorem originalPointKappaApply_add (k : J) (n : ℕ)
    (p p' : originalPointPCoefficients C n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointKappaApply C E σ k n (p+p') =
      originalPointKappaApply C E σ k n p + originalPointKappaApply C E σ k n p' := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointKappaApply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
private theorem originalPointHApply_neg (k : J) (n : ℕ) (q : originalPointQCoefficients C E n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointHApply C E σ k n (-q) = -originalPointHApply C E σ k n q := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointHApply, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

private theorem originalPointKappaApply_boundary (k : J) (n : ℕ)
    (p : originalPointPCoefficients C (n+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) n
      (originalPointKappaApply C E σ k (n+1) p) =
      originalPointKappaApply C E σ k n (originalPointPBoundary C σ n p) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointKappaApply, originalPointPBoundary, map_sum, map_smul,
    originalPointKappaColumn_chain, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_comm]

private theorem originalPointHApply_zero_boundary (k : J)
    (q : originalPointQCoefficients C E 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) 0
      (originalPointHApply C E σ k 0 q) =
      originalPointKappaApply C E σ k 0 (originalPointRightCoefficients C E σ 0 q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointHApply, originalPointKappaApply, originalPointRightCoefficients,
    map_sum, map_smul, originalPointCartierH_zero, originalPointCartierComposite,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_comm]

private theorem originalPointHApply_succ_boundary (k : J) (n : ℕ)
    (q : originalPointQCoefficients C E (n+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) (n+1)
      (originalPointHApply C E σ k (n+1) q) =
      originalPointKappaApply C E σ k (n+1) (originalPointRightCoefficients C E σ (n+1) q) -
        originalPointHApply C E σ k n (originalPointQBoundary C E σ n q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointHApply, originalPointKappaApply, originalPointRightCoefficients,
    originalPointQBoundary, map_sum, map_smul, originalPointCartierH_succ,
    originalPointCartierComposite, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro b hb <;>
    apply Finset.sum_congr rfl <;> intro a ha <;> rw [mul_comm]

/-- The actual cone convention is (P_(n+1),Q_n), with NEGATIVE Q
boundary. This is the cochain mapping-cone convention after reversing the
nonpositive resolution columns. No trace-dependent sign is inserted. -/
private def originalPointConeBoundaryZero
    (x : originalPointPCoefficients C 1 × originalPointQCoefficients C E 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPCoefficients C 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointPBoundary C σ 0 x.1 + originalPointRightCoefficients C E σ 0 x.2
private def originalPointConeBoundarySucc (n : ℕ)
    (x : originalPointPCoefficients C (n+2) × originalPointQCoefficients C E (n+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPCoefficients C (n+1) × originalPointQCoefficients C E n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointPBoundary C σ (n+1) x.1 + originalPointRightCoefficients C E σ (n+1) x.2,
    -originalPointQBoundary C E σ n x.2)

private def originalPointConeKappaZero (k : J) (p : originalPointPCoefficients C 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointKappaApply C E σ k 0 p
private def originalPointConeKappaSucc (k : J) (n : ℕ)
    (x : originalPointPCoefficients C (n+1) × originalPointQCoefficients C E n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (originalPointCoefficientRing C) C.dimension (n+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointKappaApply C E σ k (n+1) x.1 + originalPointHApply C E σ k n x.2

private theorem originalPointConeKappa_chain_zero (k : J)
    (x : originalPointPCoefficients C 1 × originalPointQCoefficients C E 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) 0
      (originalPointConeKappaSucc C E σ k 0 x) =
      originalPointConeKappaZero C E σ k (originalPointConeBoundaryZero C E σ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointConeKappaSucc, originalPointConeKappaZero,
    originalPointConeBoundaryZero, map_add, originalPointKappaApply_boundary,
    originalPointHApply_zero_boundary, originalPointKappaApply_add]

private theorem originalPointConeKappa_chain_succ (k : J) (n : ℕ)
    (x : originalPointPCoefficients C (n+2) × originalPointQCoefficients C E (n+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointEquations C E σ k) (n+1)
      (originalPointConeKappaSucc C E σ k (n+1) x) =
      originalPointConeKappaSucc C E σ k n (originalPointConeBoundarySucc C E σ n x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointConeKappaSucc, originalPointConeBoundarySucc, map_add,
    originalPointKappaApply_boundary, originalPointHApply_succ_boundary,
    originalPointKappaApply_add, originalPointHApply_neg]
  abel

/-! The actual point complex and κ as PolyData/PolyDataHom. This is the
finite-coordinate packaging needed by the EXISTING Laurent total functor.
No replacement unit complex and no comparison hypothesis occur. -/
local macro "pointIndex%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.PointIndex)
local macro "pointIndexFintype%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointIndexFintype)
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointCoordinates)
local macro "pointBasis%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointBasis)
local macro "pointCoordinatesProjection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointCoordinates_projection)
local macro "pointDifferentialMatrix%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointDifferentialMatrix)
local macro "pointDifferentialMatrixApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointDifferentialMatrix_apply)
local macro "pointProjectionDifferential%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection_differential)
local macro "pointProjectionZero%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.termProjection_zero)
local macro "pointProjectionC%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.coeffProjection_C)

local instance originalPointIndex_fintype (n q : ℕ) : Fintype (pointIndex% n q) :=
  pointIndexFintype% n q
private abbrev originalPointEquationRank (n : ℕ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Fintype.card (pointIndex% C.dimension n)
private def originalPointEquationIndex (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin (originalPointEquationRank C n) ≃ pointIndex% C.dimension n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Fintype.equivFin (pointIndex% C.dimension n)).symm

private theorem originalPointBasis_degree :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n q (a : pointIndex% n q),
    pointTermProjection% C.dimension 0 n q (pointBasis% C.dimension n q a) =
      pointBasis% C.dimension n q a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero =>
    intro q a
    cases q
    · exact pointProjectionC% C.dimension 1
    · exact PEmpty.elim a
  | succ n ih =>
    intro q a
    cases q with
    | zero => exact ih 0 a
    | succ q =>
      cases a with
      | inl a => exact Prod.ext (ih (q+1) a) (pointProjectionZero% C.dimension 0 n q)
      | inr a => exact Prod.ext (pointProjectionZero% C.dimension 0 n (q+1)) (ih q a)

private def originalPointEquationMatrix (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (a : Fin (originalPointEquationRank C (n+1))) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointDifferentialMatrix% C.dimension (originalPointEquations C E σ k) n
    (originalPointEquationIndex C n b) (originalPointEquationIndex C (n+1) a)

private theorem originalPointEquationMatrix_projected (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (a : Fin (originalPointEquationRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% 1 (originalPointEquationMatrix C E σ k n b a) =
      originalPointEquationMatrix C E σ k n b a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointEquationMatrix
  rw [← pointCoordinatesProjection%]
  change pointCoordinates% C.dimension C.dimension n
      (pointTermProjection% C.dimension (0+1) C.dimension n
        (equationDifferential (originalPointEquations C E σ k) n
          (pointBasis% C.dimension C.dimension (n+1) _))) _ = _
  rw [pointProjectionDifferential% C.dimension 0 C.dimension
    (originalPointEquations C E σ k) (originalPointEquations_projected C E σ k),
    originalPointBasis_degree]

private theorem originalPointEquationMatrix_squared (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (a : Fin (originalPointEquationRank C (n+2))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t, originalPointEquationMatrix C E σ k n b t *
      originalPointEquationMatrix C E σ k (n+1) t a) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun z => pointCoordinates% C.dimension C.dimension n z
      (originalPointEquationIndex C n b))
    (equationDifferential_squared (originalPointEquations C E σ k) n
      (pointBasis% C.dimension C.dimension (n+2) (originalPointEquationIndex C (n+2) a)))
  rw [pointDifferentialMatrixApply%, map_zero, Pi.zero_apply] at h
  simpa only [originalPointEquationMatrix, Equiv.sum_comp] using h

private theorem originalPointPolynomialEmbedding_support (d : ℤ)
    (p : originalPointCoefficientRing C) (hp : pointProjection% d p = p)
    (α : Fin (C.dimension+1) → ℤ)
    (hα : α ∈ (originalPointPolynomialEmbedding C p).support) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∀ v, 0 ≤ α v) ∧ ∑ v, α v = d := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hα)
  refine ⟨fun v => by exact_mod_cast Nat.zero_le (m v), ?_⟩
  have hd := congrArg (MvPolynomial.coeff m) hp
  change (if (∑ v, (m v : ℤ)) = d then MvPolynomial.coeff m p else 0) =
      MvPolynomial.coeff m p at hd
  by_contra hn
  rw [if_neg hn] at hd
  exact (MvPolynomial.mem_support_iff.mp hm) hd.symm

/-- Literal global homogeneous Koszul complex of the SAME original point.
The twist at column −n is O(−n), including every zero term above N. -/
private def originalPointEquationPolyData (k : J) : PolyData ℂ C.dimension where
  rank j := if j ≤ 0 then originalPointEquationRank C (-j).toNat else 0
  deg j := j
  mat j b a := if h : j ≤ 0 ∧ b < originalPointEquationRank C (-j).toNat ∧
      a < originalPointEquationRank C ((-j).toNat+1) then
    originalPointPolynomialEmbedding C
      (originalPointEquationMatrix C E σ k (-j).toNat ⟨b,h.2.1⟩ ⟨a,h.2.2⟩)
    else 0
  mat_poly j b a α hα := by
    split_ifs at hα with h
    · obtain ⟨hp,hd⟩ := originalPointPolynomialEmbedding_support C 1 _
        (originalPointEquationMatrix_projected C E σ k (-j).toNat _ _) α hα
      exact ⟨hp, by simpa using hd⟩
    · simpa using hα
  mat_mul j b a hb ha := by
    by_cases hj : j ≤ 0
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
      have hbn : b < originalPointEquationRank C n := by simpa using hb
      have han : a < originalPointEquationRank C (n+2) := by
        simpa [show -(n : ℤ)-1-1=-((n+2 : ℕ) : ℤ) by omega] using ha
      have h := congrArg (originalPointPolynomialEmbedding C)
        (originalPointEquationMatrix_squared C E σ k n ⟨b,hbn⟩ ⟨a,han⟩)
      simp only [map_sum, map_mul, map_zero] at h
      rw [← Fin.sum_univ_eq_sum_range]
      convert h using 1 <;> simp [show -(n : ℤ)-1=-((n+1 : ℕ) : ℤ) by omega]
    · simp only [if_neg hj] at hb
      exact (Nat.not_lt_zero _ hb).elim

private def originalPointKappaFiniteMatrix (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (a : Fin (originalRank C n)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointCoordinates% C.dimension C.dimension n (originalPointKappaColumn C E σ k n a)
    (originalPointEquationIndex C n b)

private theorem originalPointKappaFiniteMatrix_projected (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (a : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% ((originalDegree C n : ℤ)-n)
      (originalPointKappaFiniteMatrix C E σ k n b a) =
      originalPointKappaFiniteMatrix C E σ k n b a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointKappaFiniteMatrix
  rw [← pointCoordinatesProjection%, originalPointKappaColumn_degree]

private theorem originalPointKappaFiniteMatrix_chain (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t, originalPointKappaFiniteMatrix C E σ k n b t * originalPointPolynomialMatrix C σ n t a) =
      ∑ t, originalPointEquationMatrix C E σ k n b t *
        originalPointKappaFiniteMatrix C E σ k (n+1) t a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun z => pointCoordinates% C.dimension C.dimension n z
      (originalPointEquationIndex C n b))
    (originalPointKappaColumn_chain C E σ k n a)
  rw [pointDifferentialMatrixApply%] at h
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [originalPointEquationMatrix, originalPointKappaFiniteMatrix,
    Equiv.sum_comp, mul_comm] using h.symm

/-- The actual Pσ→Kp matrix map now feeds the existing total functor.
It is not a theorem about an arbitrary resolution or a supplied κ. -/
private def originalPointKappaPolyHom (k : J) :
    PolyDataHom (originalPointPolyData C σ) (originalPointEquationPolyData C E σ k) where
  mat j b a := if h : j ≤ 0 ∧ b < originalPointEquationRank C (-j).toNat ∧
      a < originalRank C (-j).toNat then
    originalPointPolynomialEmbedding C
      (originalPointKappaFiniteMatrix C E σ k (-j).toNat ⟨b,h.2.1⟩ ⟨a,h.2.2⟩)
    else 0
  poly j b a α hα := by
    split_ifs at hα with h
    · obtain ⟨hp,hd⟩ := originalPointPolynomialEmbedding_support C
        ((originalDegree C (-j).toNat : ℤ)-(-j).toNat) _
        (originalPointKappaFiniteMatrix_projected C E σ k (-j).toNat _ _) α hα
      refine ⟨hp, ?_⟩
      change ∑ v, α v = j - (originalPointPolyData C σ).deg j
      have hj : j = -((-j).toNat : ℤ) := by omega
      rw [hj, originalPointPolyData_degree]
      linarith
    · simpa using hα
  comm j b a hb ha := by
    by_cases hj : j ≤ 0
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
      have hbn : b < originalPointEquationRank C n := by
        simpa [originalPointEquationPolyData] using hb
      have han : a < originalRank C (n+1) := by
        simpa [originalPointPolyData, show -(n : ℤ)-1=-((n+1 : ℕ) : ℤ) by omega,
          s3bRank_nat] using ha
      have h := congrArg (originalPointPolynomialEmbedding C)
        (originalPointKappaFiniteMatrix_chain C E σ k n ⟨b,hbn⟩ ⟨a,han⟩)
      simp only [map_sum, map_mul, originalPointPolynomialMatrix_laurent] at h
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      convert h using 1 <;>
        simp [originalPointEquationPolyData, originalPointPolyData,
          show -(n : ℤ)-1=-((n+1 : ℕ) : ℤ) by omega, s3bRank_nat]
    · simp only [originalPointEquationPolyData, if_neg hj] at hb
      exact (Nat.not_lt_zero _ hb).elim

/-- Actual total maps, with the original Laurent totalization signs. -/
private abbrev originalPointKappaPrimalTotal (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointKappaPolyHom C E σ k).primalTotalMap
private abbrev originalPointKappaDualTotal (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointKappaPolyHom C E σ k).dualTotalMap


local macro "pointReconstruct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    `ArithCoh.Faltings.RRPointComparison.pointCoordinates_reconstruct)

/-! The actual point Laurent cochain in the SAME recursive coordinate slots.
Every coefficient below is fixed by the indexed equations and their retained
exterior adapter. No trace value is used to choose a representative. -/
open ArithCoh.Faltings.RRIndexedPointLaurent
open ArithCoh.SerreLambda.ExtEquationChange

/-- The retained recursive basis, now read over the literal coefficient ring
needed for the point Laurent calculation. The index set is unchanged. -/
private def originalPointRecursiveBasis (B : Type) [CommRing B] :
    ∀ n q, pointIndex% n q → EquationTerm B n q
  | 0, 0, _ => 1
  | 0, _+1, a => PEmpty.elim a
  | n+1, 0, a => originalPointRecursiveBasis B n 0 a
  | n+1, q+1, Sum.inl a => (originalPointRecursiveBasis B n (q+1) a, 0)
  | n+1, q+1, Sum.inr a => (0, originalPointRecursiveBasis B n q a)

private theorem originalPointRecursiveBasis_polynomial :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n q (a : pointIndex% n q),
    originalPointRecursiveBasis (originalPointCoefficientRing C) n q a =
      pointBasis% C.dimension n q a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero => intro q a; cases q <;> first | rfl | exact PEmpty.elim a
  | succ n ih =>
    intro q a
    cases q with
    | zero => exact ih 0 a
    | succ q => cases a <;> simp only [originalPointRecursiveBasis, pointBasis%, ih]

/-- The order is the actual recursive left-insertion order, not a freshly
chosen orientation. -/
private def originalPointBasisColumns : ∀ n q, pointIndex% n q → Fin q → Fin n
  | 0, 0, _, z => Fin.elim0 z
  | 0, _+1, a, _ => PEmpty.elim a
  | n+1, 0, _, z => Fin.elim0 z
  | n+1, q+1, Sum.inl a, z => (originalPointBasisColumns n (q+1) a z).castSucc
  | n+1, q+1, Sum.inr a, z =>
      Fin.cases (Fin.last n) (fun z => (originalPointBasisColumns n q a z).castSucc) z

private theorem originalPointIndex_degree_le : ∀ n q, pointIndex% n q → q ≤ n
  | _, 0, _ => Nat.zero_le _
  | 0, _+1, a => PEmpty.elim a
  | n+1, q+1, Sum.inl a => (originalPointIndex_degree_le n (q+1) a).trans (Nat.le_succ n)
  | n+1, q+1, Sum.inr a => Nat.succ_le_succ (originalPointIndex_degree_le n q a)

private theorem originalPointRecursiveBasis_zero (B : Type) [CommRing B] :
    ∀ n (a : pointIndex% n 0),
      equationZeroEquiv B n (originalPointRecursiveBasis B n 0 a) = 1
  | 0, _ => rfl
  | n+1, a => originalPointRecursiveBasis_zero B n a

/-- Exterior image of each actual recursive basis vector. This is the
existing adapter, not a new equivalence of equation complexes. -/
private theorem originalPointRecursiveBasis_exterior (B : Type) [CommRing B] :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n q (a : pointIndex% n q),
      equationExteriorEquiv B n q (originalPointRecursiveBasis B n q a) =
        exteriorPower.ιMulti B q (fun r => Pi.basisFun B (Fin n)
          (originalPointBasisColumns n q a r)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero =>
    intro q a
    cases q with
    | zero =>
      apply Subtype.ext
      simp [equationExteriorEquiv_zero_coe, originalPointRecursiveBasis_zero]
    | succ q => exact PEmpty.elim a
  | succ n ih =>
    intro q a
    cases q with
    | zero =>
      apply Subtype.ext
      simp [equationExteriorEquiv_zero_coe, originalPointRecursiveBasis_zero]
    | succ q =>
      cases a with
      | inl a =>
        apply Subtype.ext
        rw [equationExteriorEquiv_succ_coe, ih]
        simp only [map_zero, Submodule.coe_zero, mul_zero, add_zero,
          exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
        congr 1
        funext r
        exact coordinateInclusion_basis B n _
      | inr a =>
        apply Subtype.ext
        rw [equationExteriorEquiv_succ_coe, ih]
        simp only [map_zero, Submodule.coe_zero, zero_add,
          exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
          ExteriorAlgebra.ιMulti_succ_apply]
        congr 2
        · exact lastVector_basis B n
        · congr 1
          funext r
          exact coordinateInclusion_basis B n _

private theorem originalPointColumn_basis {B : Type} [CommRing B]
    (i : Fin (C.dimension+1)) (a : Fin C.dimension → B)
    (s : Fin (C.dimension+1)) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointColumn i a s (Pi.basisFun B (Fin C.dimension) r) =
      (if s = i.succAbove r then 1 else 0) - (if s = i then a r else 0) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp [pointColumn, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- This finite determinant is only the value of the inherited exterior
functional on one inherited basis vector. It gives coefficient extension
without inventing a different point resolution. -/
private theorem originalPointExterior_basis {B : Type} [CommRing B]
    (i : Fin (C.dimension+1)) (a : Fin C.dimension → B) (n : ℕ)
    (I : Finset (Fin (C.dimension+1))) (hI : (Finset.univ \ I).card = n)
    (b : pointIndex% C.dimension n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointExteriorCoefficient i a n I hI (originalPointRecursiveBasis B C.dimension n b) =
      (-1 : B)^((∑ r ∈ Finset.univ \ I, r.val)+n) *
        (Matrix.of fun r t =>
          (if (Finset.univ \ I).orderEmbOfFin hI t =
              i.succAbove (originalPointBasisColumns C.dimension n b r) then 1 else 0) -
          (if (Finset.univ \ I).orderEmbOfFin hI t = i
              then a (originalPointBasisColumns C.dimension n b r) else 0)).det := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [pointExteriorCoefficient, LinearMap.smul_apply, LinearMap.comp_apply,
    originalPointRecursiveBasis_exterior, exteriorPower.pairingDual_ιMulti_ιMulti,
    originalPointColumn_basis, smul_eq_mul]

private theorem originalPointExterior_basis_map {B B' : Type} [CommRing B] [CommRing B']
    (φ : B →+* B') (i : Fin (C.dimension+1)) (a : Fin C.dimension → B) (n : ℕ)
    (I : Finset (Fin (C.dimension+1))) (hI : (Finset.univ \ I).card = n)
    (b : pointIndex% C.dimension n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    φ (pointExteriorCoefficient i a n I hI
        (originalPointRecursiveBasis B C.dimension n b)) =
      pointExteriorCoefficient i (φ ∘ a) n I hI
        (originalPointRecursiveBasis B' C.dimension n b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointExterior_basis, originalPointExterior_basis,
    map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext r t
  simp only [RingHom.mapMatrix_apply, Matrix.of_apply, map_sub,
    apply_ite φ, map_one, map_zero, Function.comp_apply]

/-- Componentwise extension of the SAME finite recursive equation term.
Only the two concrete coefficient maps to the Laurent ring are used below. -/
private def originalPointTermMap {B B' : Type} [CommRing B] [CommRing B']
    (φ : B →+* B') : ∀ n q, EquationTerm B n q →+ EquationTerm B' n q
  | 0, 0 => φ.toAddMonoidHom
  | 0, _+1 => 0
  | n+1, 0 => originalPointTermMap φ n 0
  | n+1, q+1 => (originalPointTermMap φ n (q+1)).prodMap (originalPointTermMap φ n q)

private theorem originalPointTermMap_smul {B B' : Type} [CommRing B] [CommRing B']
    (φ : B →+* B') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n q (r : B) (x : EquationTerm B n q),
      originalPointTermMap φ n q (r • x) = φ r • originalPointTermMap φ n q x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero => intro q r x; cases q <;> first | exact φ.map_mul r x | exact Subsingleton.elim _ _
  | succ n ih =>
    intro q r x
    cases q with
    | zero => exact ih 0 r x
    | succ q => exact Prod.ext (ih (q+1) r x.1) (ih q r x.2)

private theorem originalPointTermMap_zero_equiv {B B' : Type} [CommRing B] [CommRing B']
    (φ : B →+* B') (n : ℕ) (x : EquationTerm B n 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationZeroEquiv B' n (originalPointTermMap φ n 0 x) =
      φ (equationZeroEquiv B n x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction n with
  | zero => rfl
  | succ n ih => exact ih x

private theorem originalPointTermMap_basis {B B' : Type} [CommRing B] [CommRing B']
    (φ : B →+* B') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n q (b : pointIndex% n q),
      originalPointTermMap φ n q (originalPointRecursiveBasis B n q b) =
        originalPointRecursiveBasis B' n q b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero => intro q b; cases q <;> first | exact φ.map_one | exact PEmpty.elim b
  | succ n ih =>
    intro q b
    cases q with
    | zero => exact ih 0 b
    | succ q => cases b <;> simp [originalPointRecursiveBasis, originalPointTermMap, ih]

private theorem originalPointTermMap_differential {B B' : Type} [CommRing B] [CommRing B']
    (φ : B →+* B') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n (F : Fin n → B) q (x : EquationTerm B n (q+1)),
      originalPointTermMap φ n q (equationDifferential F q x) =
        equationDifferential (φ ∘ F) q (originalPointTermMap φ n (q+1) x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero => intro F q x; simp
  | succ n ih =>
    intro F q x
    rcases x with ⟨x,y⟩
    cases q with
    | zero =>
      simp only [equationDifferential_succ_zero, map_add,
        originalPointTermMap_smul, originalPointTermMap, AddMonoidHom.prodMap_apply]
      rw [ih]
      rfl
    | succ q =>
      apply Prod.ext <;>
        simp only [equationDifferential_succ_succ, originalPointTermMap,
          AddMonoidHom.prodMap_apply, map_add, map_neg,
          originalPointTermMap_smul, ih, Function.comp_apply]

local notation "LA" => AddMonoidAlgebra ℂ (Fin (C.dimension+1) → ℤ)

/-- The actual polynomial equation matrix after the EXISTING Laurent
embedding is the differential on exactly the corresponding Laurent basis. -/
private theorem originalPointLaurent_differential_basis (k : J) (n : ℕ)
    (a : Fin (originalPointEquationRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential
      ((originalPointPolynomialEmbedding C) ∘ originalPointEquations C E σ k) n
      (originalPointRecursiveBasis LA C.dimension (n+1)
        (originalPointEquationIndex C (n+1) a)) =
      ∑ b : Fin (originalPointEquationRank C n),
        originalPointPolynomialEmbedding C (originalPointEquationMatrix C E σ k n b a) •
          originalPointRecursiveBasis LA C.dimension n (originalPointEquationIndex C n b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← originalPointTermMap_basis (originalPointPolynomialEmbedding C),
    ← originalPointTermMap_differential, originalPointRecursiveBasis_polynomial]
  have h := congrArg (originalPointTermMap (originalPointPolynomialEmbedding C) C.dimension n)
    (pointReconstruct% C.dimension C.dimension n
      (equationDifferential (originalPointEquations C E σ k) n
        (pointBasis% C.dimension C.dimension (n+1) (originalPointEquationIndex C (n+1) a))))
  simp only [map_sum, originalPointTermMap_smul,
    ← originalPointRecursiveBasis_polynomial, originalPointTermMap_basis] at h
  simpa only [originalPointEquationMatrix, pointDifferentialMatrix%,
    Equiv.sum_comp] using h.symm

/-- Literal actual degree-N total representative, in the retained point
PolyData slots. Outside those slots its entries are exactly zero. -/
private def originalPointLaurentAmb (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Amb ℂ C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  fun j l =>
  if h : 0 ≤ j ∧ l < originalPointEquationRank C j.toNat then
    fun I => pointLaurentComponent (originalPointChart C E σ k)
      (originalPointCoordinates C E σ k) j.toNat I
        (originalPointRecursiveBasis ℂ C.dimension j.toNat
          (originalPointEquationIndex C j.toNat ⟨l,h.2⟩))
  else 0

private theorem originalPointLaurentAmb_mem (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointLaurentAmb C E σ k ∈
      (totG ℂ C.dimension (originalPointEquationPolyData C E σ k)
        (allSlots _) (allSlots_ok _)).X C.dimension := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro j l
  constructor
  · intro hl
    have hj : 0 ≤ j := by
      by_contra hn
      have : ¬ -j ≤ 0 := by omega
      simp [allSlots, originalPointEquationPolyData, this] at hl
    have hl' : l < originalPointEquationRank C j.toNat := by
      simpa [allSlots, originalPointEquationPolyData, hj] using hl
    rw [originalPointLaurentAmb, dif_pos ⟨hj,hl'⟩]
    have hjN := originalPointIndex_degree_le C.dimension j.toNat
      (originalPointEquationIndex C j.toNat ⟨l,hl'⟩)
    refine ⟨fun I => ?_, fun I hI => ?_⟩
    · by_cases hcard : (Finset.univ \ I).card = j.toNat
      · convert pointLaurentComponent_adm (originalPointChart C E σ k)
          (originalPointCoordinates C E σ k) j.toNat I hcard _ using 1
        simp only [PolyData.dual_deg, originalPointEquationPolyData]
        omega
      · simp only [pointLaurentComponent, dif_neg hcard, LinearMap.zero_apply]
        exact adm_zero _ _
    · have hcard : (Finset.univ \ I).card ≠ j.toNat := by
        intro he
        have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
        simp only [Finset.card_univ, Fintype.card_fin, he] at hh
        apply hI
        constructor <;> omega
      simp only [pointLaurentComponent, dif_neg hcard, LinearMap.zero_apply]
  · intro hl
    have hnot : ¬ (0 ≤ j ∧ l < originalPointEquationRank C j.toNat) := by
      rintro ⟨hj,hll⟩
      exact hl (by simpa [allSlots, originalPointEquationPolyData, hj] using hll)
    exact dif_neg hnot

private def originalPointLaurentTerm (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG ℂ C.dimension (originalPointEquationPolyData C E σ k)
      (allSlots _) (allSlots_ok _)).X C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ⟨originalPointLaurentAmb C E σ k, originalPointLaurentAmb_mem C E σ k⟩

/-- The exact Laurent coefficient readback on each fixed recursive basis.
This is what allows the existing numerator-cancellation theorem to be used
on the ACTUAL polynomial differential, rather than a different local model. -/
private theorem originalPointLaurentAmb_localized (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C n)) (I : Finset (Fin (C.dimension+1)))
    (hI : (Finset.univ \ I).card = n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    toLaurentAlg (originalPointLaurentAmb C E σ k n b I) =
      pointLocalizedEntry (originalPointChart C E σ k)
        (originalPointCoordinates C E σ k) n I hI
        (originalPointRecursiveBasis LA C.dimension n (originalPointEquationIndex C n b)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointLaurentAmb, dif_pos (by simp [b.isLt]),
    pointLaurentComponent_apply]
  unfold pointLocalizedEntry
  rw [← originalPointExterior_basis_map (algebraMap ℂ LA)]
  change Finsupp.single _ _ = Finsupp.single _ 1 * AddMonoidAlgebra.single 0 _
  rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]


local macro "pointLaurentX%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRIndexedPointLaurentCocycle
    `ArithCoh.Faltings.RRIndexedPointLaurent.pointLaurentX)
local macro "pointEraseCard%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRIndexedPointLaurentCocycle
    `ArithCoh.Faltings.RRIndexedPointLaurent.pointEraseComplement_card)

private theorem originalPointEquations_laurent (k : J) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointPolynomialEmbedding C (originalPointEquations C E σ k r) =
      pointLaurentX% ((originalPointChart C E σ k).succAbove r) -
        algebraMap ℂ LA (originalPointCoordinates C E σ k r) *
          pointLaurentX% (originalPointChart C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointEquations, map_sub, map_mul, originalPointPolynomialEmbedding,
    polyToL_C, pointLaurentX%]
  congr 1 <;> congr 1 <;>
    change Finsupp.mapDomain _ (Finsupp.single _ 1) = _ <;>
    rw [Finsupp.mapDomain_single] <;>
    congr 1 <;> ext v <;> simp [expHom, Pi.single_apply, Finsupp.single_apply]

/-- The horizontal part of the actual PolyData differential is the literal
point Koszul term of the retained numerator-cancellation identity. -/
private theorem originalPointLaurent_horizontal (k : J) (n : ℕ)
    (a : Fin (originalPointEquationRank C (n+1)))
    (I : Finset (Fin (C.dimension+1))) (hI : (Finset.univ \ I).card = n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ b : Fin (originalPointEquationRank C n),
      originalPointPolynomialEmbedding C (originalPointEquationMatrix C E σ k n b a) *
        toLaurentAlg (originalPointLaurentAmb C E σ k n b I)) =
      pointLocalizedEntry (originalPointChart C E σ k)
        (originalPointCoordinates C E σ k) n I hI
        (equationDifferential
          (fun r => pointLaurentX% ((originalPointChart C E σ k).succAbove r) -
            algebraMap ℂ LA (originalPointCoordinates C E σ k r) *
              pointLaurentX% (originalPointChart C E σ k)) n
          (originalPointRecursiveBasis LA C.dimension (n+1)
            (originalPointEquationIndex C (n+1) a))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hF : ((originalPointPolynomialEmbedding C) ∘ originalPointEquations C E σ k) =
      fun r => pointLaurentX% ((originalPointChart C E σ k).succAbove r) -
        algebraMap ℂ LA (originalPointCoordinates C E σ k r) *
          pointLaurentX% (originalPointChart C E σ k) :=
    funext (originalPointEquations_laurent C E σ k)
  rw [← hF, originalPointLaurent_differential_basis]
  simp_rw [originalPointLaurentAmb_localized C E σ k n _ I hI]
  unfold pointLocalizedEntry
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- CLOSEDNESS OF THE ACTUAL POINT TOTAL REPRESENTATIVE. This consumes the
indexed point equations, the SAME finite matrices, their coefficient map,
and the existing totalization sign (horizontal sign +1 in degree N).
No cycle or trace assertion is accepted as an input. -/
private theorem originalPointLaurentTerm_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG ℂ C.dimension (originalPointEquationPolyData C E σ k)
      (allSlots _) (allSlots_ok _)).D C.dimension
      (originalPointLaurentTerm C E σ k).val = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let Q := originalPointEquationPolyData C E σ k
  let T := totG ℂ C.dimension Q (allSlots Q) (allSlots_ok Q)
  let y := originalPointLaurentTerm C E σ k
  have hz := T.D_mem (C.dimension : ℤ) y.val y.property
  funext j l I
  by_cases hs : allSlots Q (-j) l
  · have hj : 0 ≤ j := by
      by_contra hn
      have : ¬ -j ≤ 0 := by omega
      simp [Q, allSlots, originalPointEquationPolyData, this] at hs
    have hl : l < originalPointEquationRank C j.toNat := by
      simpa [Q, allSlots, originalPointEquationPolyData, hj] using hs
    have hjN := originalPointIndex_degree_le C.dimension j.toNat
      (originalPointEquationIndex C j.toNat ⟨l,hl⟩)
    by_cases hj0 : j = 0
    · subst j
      exact ((hz 0 l).1 hs).2 I (by
        intro hc
        have hb := Finset.card_le_univ I
        simp only [Fintype.card_fin] at hb
        omega)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n+1 : ℕ) := ⟨j.toNat-1, by omega⟩
      have hl' : l < originalPointEquationRank C (n+1) := by simpa using hl
      let a : Fin (originalPointEquationRank C (n+1)) := ⟨l,hl'⟩
      by_cases hI : (Finset.univ \ I).card = n
      · have hc := pointLocalizedEntry_differential (originalPointChart C E σ k)
          (originalPointCoordinates C E σ k) n I hI
          (originalPointRecursiveBasis LA C.dimension (n+1)
            (originalPointEquationIndex C (n+1) a))
        rw [← originalPointLaurent_horizontal C E σ k n a I hI] at hc
        have hfaces (s : I) :
            pointLocalizedEntry (originalPointChart C E σ k)
              (originalPointCoordinates C E σ k) (n+1) (I.erase s.val)
              (pointEraseCard% n I hI s.val s.property)
              (originalPointRecursiveBasis LA C.dimension (n+1)
                (originalPointEquationIndex C (n+1) a)) =
            toLaurentAlg (originalPointLaurentAmb C E σ k (n+1) l (I.erase s.val)) :=
          (originalPointLaurentAmb_localized C E σ k (n+1) a _ _).symm
        simp_rw [hfaces] at hc
        change totD Q.dual (fun j l => allSlots Q (-j) l)
          (fun _ => 1) (((C.dimension : ℤ)-C.dimension).negOnePow)
          (originalPointLaurentAmb C E σ k) (n+1) l I = 0
        rw [totD_apply, if_pos hs]
        simp only [sub_self, Int.negOnePow_zero, Units.val_one, one_smul,
          Pi.add_apply, Finset.sum_apply, CechSys.System.d_apply]
        rw [← Fin.sum_univ_eq_sum_range]
        convert hc using 1
        · rw [Finset.sum_coe_sort I]
          apply Finset.sum_congr rfl
          intro s hs
          simp only [smul_eq_mul, Int.cast_smul_eq_zsmul,
            CechSys.constSys, LinearMap.id_apply]
        · apply Finset.sum_congr rfl
          intro b hb
          simp only [Q, PolyData.dual_mat, originalPointEquationPolyData,
            show (1 : ℤ)-(n+1) = -(n : ℤ) by omega,
            show ((n+1 : ℕ) : ℤ)-1 = n by omega,
            dif_pos (by simp [b.isLt,hl']), mulCochain]
      · exact ((hz (n+1) l).1 hs).2 I (by
          intro hc
          have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
          simp only [Finset.card_univ, Fintype.card_fin] at hh
          apply hI
          omega)
  · change totD Q.dual (fun j l => allSlots Q (-j) l)
      (fun _ => 1) (((C.dimension : ℤ)-C.dimension).negOnePow)
      (originalPointLaurentAmb C E σ k) j l I = 0
    rw [totD_apply, if_neg hs]
    rfl

/-- The literal point cycle pulled back by the ACTUAL κ. This is an element
of the ORIGINAL Pσ total, not a point Ext class used at the curve codimension. -/
private def originalPointCurveTotalRepresentative (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((originalPointKappaDualTotal C E σ k).f C.dimension)
    (originalPointLaurentTerm C E σ k)

private theorem originalPointCurveTotalRepresentative_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG ℂ C.dimension (originalPointPolyData C σ)
      (allSlots _) (allSlots_ok _)).D C.dimension
      (originalPointCurveTotalRepresentative C E σ k).val = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := (originalPointKappaPolyHom C E σ k).dual.columnMap_D
    (fun _ => 1) (((C.dimension : ℤ)-C.dimension).negOnePow)
      (originalPointLaurentTerm C E σ k).val
  rw [originalPointLaurentTerm_closed, map_zero] at h
  exact h.symm


/-! THE SAME ORIGINAL CARTIER CONE, IN LAURENT TOTAL COORDINATES.
The only homotopy used is the previously constructed homogeneous H with
prescribed zero augmentation. The fixed degree-N sign is derived below. -/
private def originalPointCommonPolyData :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    PolyData ℂ C.dimension := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let Q := commonTwistPolyData (𝓞 K) C.dimension GI GX ιI C.dimension_pos
  let c := originalPointLaurentScalarMap C σ
  refine { rank := Q.rank, deg := Q.deg,
    mat := fun j b a => c (toLaurentAlg (Q.mat j b a)),
    mat_poly := ?_, mat_mul := ?_ }
  · intro j b a α hα
    apply Q.mat_poly j b a α
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hα) (by
      change (σ.comp (algebraMap (𝓞 K) K)) ((Q.mat j b a) α) = 0
      rw [hz,map_zero])
  · intro j b a hb ha
    have h := congrArg c (Q.mat_mul j b a hb ha)
    simpa only [map_sum,map_mul,map_zero] using h

private def originalPointCommonRightPolyHom :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    PolyDataHom (originalPointCommonPolyData C E σ) (originalPointPolyData C σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := commonTwistPolyRight (𝓞 K) C.dimension GI GX ιI C.dimension_pos
  let c := originalPointLaurentScalarMap C σ
  refine { mat := fun j b a => c (toLaurentAlg (r.mat j b a)), poly := ?_, comm := ?_ }
  · intro j b a α hα
    apply r.poly j b a α
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hα) (by
      change (σ.comp (algebraMap (𝓞 K) K)) ((r.mat j b a) α) = 0
      rw [hz,map_zero])
  · intro j b a hb ha
    have h := congrArg c (r.comm j b a hb ha)
    simpa only [map_sum,map_mul] using h

private def originalPointHFiniteMatrix (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C (n+1))) (a : Fin (originalCommonRank C E n)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointCoordinates% C.dimension C.dimension (n+1)
    (originalPointCartierH C E σ k n a) (originalPointEquationIndex C (n+1) b)

private theorem originalPointHFiniteMatrix_projected (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C (n+1))) (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointProjection% ((originalCommonDegree C E n : ℤ)-(n+1))
      (originalPointHFiniteMatrix C E σ k n b a) =
        originalPointHFiniteMatrix C E σ k n b a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointHFiniteMatrix
  rw [← pointCoordinatesProjection%, originalPointCartierH_degree]

private theorem originalPointHFiniteMatrix_zero (k : J)
    (b : Fin (originalPointEquationRank C 0)) (a : Fin (originalCommonRank C E 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t, originalPointEquationMatrix C E σ k 0 b t *
      originalPointHFiniteMatrix C E σ k 0 t a) =
      ∑ t, originalPointKappaFiniteMatrix C E σ k 0 b t *
        originalCommonRightPolynomial C E σ 0 t a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun z => pointCoordinates% C.dimension C.dimension 0 z
    (originalPointEquationIndex C 0 b)) (originalPointCartierH_zero C E σ k a)
  rw [pointDifferentialMatrixApply%] at h
  simp only [originalPointCartierComposite,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul] at h
  simpa only [originalPointEquationMatrix,originalPointHFiniteMatrix,
    originalPointKappaFiniteMatrix,Equiv.sum_comp,mul_comm] using h

private theorem originalPointHFiniteMatrix_succ (k : J) (n : ℕ)
    (b : Fin (originalPointEquationRank C (n+1)))
    (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ t, originalPointEquationMatrix C E σ k (n+1) b t *
      originalPointHFiniteMatrix C E σ k (n+1) t a) =
      (∑ t, originalPointKappaFiniteMatrix C E σ k (n+1) b t *
        originalCommonRightPolynomial C E σ (n+1) t a) -
      ∑ t, originalPointHFiniteMatrix C E σ k n b t *
        originalCommonPolynomialMatrix C E σ n t a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun z => pointCoordinates% C.dimension C.dimension (n+1) z
    (originalPointEquationIndex C (n+1) b)) (originalPointCartierH_succ C E σ k n a)
  rw [pointDifferentialMatrixApply%] at h
  simp only [originalPointCartierComposite,map_sub,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [originalPointEquationMatrix,originalPointHFiniteMatrix,
    originalPointKappaFiniteMatrix,Equiv.sum_comp,mul_comm] using h

/-- H-transpose on the actual point representative, one column to the left.
Its coefficient degrees are e_n−n−1, exactly what the original common twist
requires. There is no cone or residue normalization input. -/
private def originalPointCartierTotalPrimitive (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Amb ℂ C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  fun j a =>
  if h : 0 ≤ j ∧ a < originalCommonRank C E j.toNat then
    ∑ b : Fin (originalPointEquationRank C (j.toNat+1)),
      mulCochain (originalPointPolynomialEmbedding C
        (originalPointHFiniteMatrix C E σ k j.toNat b ⟨a,h.2⟩))
          (originalPointLaurentAmb C E σ k (j+1) b)
  else 0

private theorem originalPointCartierTotalPrimitive_mem (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCartierTotalPrimitive C E σ k ∈
      (totG ℂ C.dimension (originalPointCommonPolyData C E σ)
        (allSlots _) (allSlots_ok _)).X ((C.dimension : ℤ)-1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro j a
  constructor
  · intro ha
    have hj : 0 ≤ j := by
      by_contra hn
      simp [allSlots,originalPointCommonPolyData,commonTwistPolyData,
        commonTwistRank,show ¬ -j ≤ 0 by omega] at ha
    have ha' : a < originalCommonRank C E j.toNat := by
      simpa [allSlots,originalPointCommonPolyData,commonTwistPolyData,
        commonTwistRank,show -j ≤ 0 by omega] using ha
    rw [originalPointCartierTotalPrimitive,dif_pos ⟨hj,ha'⟩]
    apply sum_mem
    intro b hb
    have hm := ((originalPointLaurentTerm C E σ k).property (j+1) b).1
      (by simp [allSlots,originalPointEquationPolyData,b.isLt,hj])
    apply mulCochain_mem
      (originalPointPolynomialEmbedding_support C _ _
        (originalPointHFiniteMatrix_projected C E σ k j.toNat b ⟨a,ha'⟩)) _ hm
    simp only [PolyData.dual_deg,originalPointEquationPolyData,
      originalPointCommonPolyData,commonTwistPolyData]
    rw [commonTwistDeg_nat (𝓞 K) C.dimension GI GX ιI j.toNat (by omega)]
    dsimp only [originalCommonDegree]
    omega
  · intro ha
    apply dif_neg
    rintro ⟨hj,ha'⟩
    apply ha
    simpa [allSlots,originalPointCommonPolyData,commonTwistPolyData,
      commonTwistRank,show -j ≤ 0 by omega] using ha'

/-- The exact fixed-degree cone equation. The MINUS sign is forced by the
original dual-total horizontal signs: +1 at N, −1 at N−1. -/
private theorem originalPointCartierTotalPrimitive_boundary (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG ℂ C.dimension (originalPointCommonPolyData C E σ)
      (allSlots _) (allSlots_ok _)).D ((C.dimension : ℤ)-1)
      (originalPointCartierTotalPrimitive C E σ k) =
      -((originalPointCommonRightPolyHom C E σ).dual.columnMap
        (originalPointCurveTotalRepresentative C E σ k).val) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hy := originalPointLaurentTerm_closed C E σ k
  funext j a I
  by_cases ha : allSlots (originalPointCommonPolyData C E σ) (-j) a
  · have hj : 0 ≤ j := by
      by_contra hn
      simp [allSlots,originalPointCommonPolyData,commonTwistPolyData,
        commonTwistRank,show ¬ -j ≤ 0 by omega] at ha
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat,by omega⟩
    have ha' : a < originalCommonRank C E n := by
      simpa [allSlots,originalPointCommonPolyData,commonTwistPolyData,
        commonTwistRank_nat] using ha
    -- hy at column n+1 is precisely d_Cech y_(n+1) = −d_K^t y_n.
    have hcol (b : Fin (originalPointEquationRank C (n+1))) :=
      congrFun (congrFun (congrFun hy (n+1)) b) I
    simp only [totG,totCx,totD_apply,sub_self,Int.negOnePow_zero,
      Units.val_one,one_smul,PolyData.dual_mat,PolyData.dual_rank] at hcol
    have hm0 := fun b => congrArg (originalPointPolynomialEmbedding C)
      (originalPointHFiniteMatrix_zero C E σ k b ⟨a,ha'⟩)
    have hms := fun n b a => congrArg (originalPointPolynomialEmbedding C)
      (originalPointHFiniteMatrix_succ C E σ k n b a)
    simp only [map_sum,map_sub,map_mul] at hm0 hms
    -- Expand only the actual matrices. The following finite-sum rewrites
    -- substitute the two already-proved H equations, including degree zero.
    cases n with
    | zero =>
      simp only [totG,totCx,totD_apply,if_pos ha,
        show (C.dimension : ℤ)-((C.dimension : ℤ)-1)=1 by omega,
        Int.negOnePow_one,Units.val_neg,Units.val_one,neg_one_smul,
        originalPointCartierTotalPrimitive,PolyData.dual_mat,
        PolyDataHom.columnMap_apply,originalPointCurveTotalRepresentative]
      simp_rw [map_sum,d_mulCochain,mulCochain_sum',mulCochain_mulCochain]
      simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hm0]
      simp only [Finset.sum_mul,Finset.mul_sum]
      simpa [originalPointCommonRightPolyHom,originalPointCommonPolyData,
        originalPointPolyData,originalPointEquationPolyData,originalPointKappaPolyHom,
        commonTwistComparisonMat_nat,originalCommonRightPolynomial,
        originalPointTwistPolynomial_laurent,originalPointLaurentAmb,
        originalPointCartierTotalPrimitive,commonTwistRank_nat,
        s3bRank_nat,mul_comm,mul_left_comm,mul_assoc] using
        Finset.sum_eq_zero (fun b _ => congrArg
          (fun z => originalPointPolynomialEmbedding C
            (originalPointHFiniteMatrix C E σ k 0 b ⟨a,ha'⟩) * z) (hcol b))
    | succ n =>
      simp only [totG,totCx,totD_apply,if_pos ha,
        show (C.dimension : ℤ)-((C.dimension : ℤ)-1)=1 by omega,
        Int.negOnePow_one,Units.val_neg,Units.val_one,neg_one_smul,
        originalPointCartierTotalPrimitive,PolyData.dual_mat,
        PolyDataHom.columnMap_apply,originalPointCurveTotalRepresentative]
      simp_rw [map_sum,d_mulCochain,mulCochain_sum',mulCochain_mulCochain]
      simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hms n]
      simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
      have hc := Finset.sum_eq_zero (fun b _ => congrArg
        (fun z => originalPointPolynomialEmbedding C
          (originalPointHFiniteMatrix C E σ k (n+1) b ⟨a,ha'⟩) * z) (hcol b))
      simpa [originalPointCommonRightPolyHom,originalPointCommonPolyData,
        originalPointPolyData,originalPointEquationPolyData,originalPointKappaPolyHom,
        commonTwistComparisonMat_nat,commonTwistMat_nat,
        originalCommonRightPolynomial,originalCommonPolynomialMatrix,
        originalPointTwistPolynomial_laurent,originalPointCartierTotalPrimitive,
        commonTwistRank_nat,s3bRank_nat,
        mul_comm,mul_left_comm,mul_assoc,Finset.sum_comm,sub_eq_add_neg] using hc
  · simp [totG,totCx,totD_apply,ha,PolyDataHom.columnMap_apply,PolyData.dual_rank]

/-- The ACTUAL two entries of the original dual Cartier cone cycle.
MappingCone's order is source[1] then target, so this pair records (κᵗy,Hᵗy).
No mapping-cone isomorphism is used to alter its coefficient. -/
private def originalPointCartierConeEntries (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointCurveTotalRepresentative C E σ k,
    (⟨originalPointCartierTotalPrimitive C E σ k,
      originalPointCartierTotalPrimitive_mem C E σ k⟩ :
      (totG ℂ C.dimension (originalPointCommonPolyData C E σ)
        (allSlots _) (allSlots_ok _)).X ((C.dimension : ℤ)-1)))

private theorem originalPointCartierConeEntries_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG ℂ C.dimension (originalPointCommonPolyData C E σ)
      (allSlots _) (allSlots_ok _)).D ((C.dimension : ℤ)-1)
      (originalPointCartierConeEntries C E σ k).2.val +
      (originalPointCommonRightPolyHom C E σ).dual.columnMap
        (originalPointCartierConeEntries C E σ k).1.val = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointCartierTotalPrimitive_boundary]
  exact neg_add_cancel _

/-! The literal mapping-cone term and its computed triangle sign. -/
private abbrev originalPointCartierDualTotalArrow :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointCommonRightPolyHom C E σ).dualTotalMap

private def originalPointCartierConeTerm (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CochainComplex.mappingCone (originalPointCartierDualTotalArrow C E σ)).X
      ((C.dimension : ℤ)-1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (CochainComplex.mappingCone.inl (originalPointCartierDualTotalArrow C E σ)).v
      C.dimension ((C.dimension : ℤ)-1) (by omega)
        (originalPointCurveTotalRepresentative C E σ k) +
    (CochainComplex.mappingCone.inr (originalPointCartierDualTotalArrow C E σ)).f
      ((C.dimension : ℤ)-1)
        ⟨originalPointCartierTotalPrimitive C E σ k,
          originalPointCartierTotalPrimitive_mem C E σ k⟩

private theorem originalPointCartierConeTerm_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CochainComplex.mappingCone (originalPointCartierDualTotalArrow C E σ)).d
        ((C.dimension : ℤ)-1) C.dimension
      (originalPointCartierConeTerm C E σ k) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := originalPointCartierDualTotalArrow C E σ
  have hcurve :
      (totG ℂ C.dimension (originalPointPolyData C σ)
        (allSlots _) (allSlots_ok _)).complex.d C.dimension (C.dimension+1)
          (originalPointCurveTotalRepresentative C E σ k) = 0 := by
    apply Subtype.ext
    exact originalPointCurveTotalRepresentative_closed C E σ k
  have hcommon :
      (totG ℂ C.dimension (originalPointCommonPolyData C E σ)
        (allSlots _) (allSlots_ok _)).complex.d ((C.dimension : ℤ)-1) C.dimension
          ⟨originalPointCartierTotalPrimitive C E σ k,
            originalPointCartierTotalPrimitive_mem C E σ k⟩ =
        -(r.f C.dimension) (originalPointCurveTotalRepresentative C E σ k) := by
    apply Subtype.ext
    exact originalPointCartierTotalPrimitive_boundary C E σ k
  have hl := congrArg
    (fun f => f (originalPointCurveTotalRepresentative C E σ k))
    (CochainComplex.mappingCone.inl_v_d r
      C.dimension ((C.dimension : ℤ)-1) (C.dimension+1) (by omega) (by omega))
  have hr := congrArg (fun f => f
    (⟨originalPointCartierTotalPrimitive C E σ k,
      originalPointCartierTotalPrimitive_mem C E σ k⟩ :
      (totG ℂ C.dimension (originalPointCommonPolyData C E σ)
        (allSlots _) (allSlots_ok _)).X ((C.dimension : ℤ)-1)))
    (CochainComplex.mappingCone.inr_f_d r ((C.dimension : ℤ)-1) C.dimension)
  change _ = 0
  rw [originalPointCartierConeTerm,map_add,hl,hr]
  simp only [ModuleCat.comp_apply,LinearMap.sub_apply,hcurve,map_zero,sub_zero,
    hcommon,map_neg,add_neg_cancel]

/-- The left cone coordinate is literally the actual κ pullback. -/
private theorem originalPointCartierConeTerm_fst (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CochainComplex.mappingCone.fst
      (originalPointCartierDualTotalArrow C E σ)).1.v
        ((C.dimension : ℤ)-1) C.dimension (by omega)
          (originalPointCartierConeTerm C E σ k) =
      originalPointCurveTotalRepresentative C E σ k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointCartierConeTerm,map_add]
  simp only [← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_fst_v,
    CochainComplex.mappingCone.inr_f_fst_v,
    ModuleCat.id_apply,ModuleCat.zero_apply,add_zero]

/-- The right coordinate is Hᵗy, not an arbitrarily chosen local primitive. -/
private theorem originalPointCartierConeTerm_snd (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CochainComplex.mappingCone.snd
      (originalPointCartierDualTotalArrow C E σ)).v
        ((C.dimension : ℤ)-1) ((C.dimension : ℤ)-1) (by omega)
          (originalPointCartierConeTerm C E σ k) =
      ⟨originalPointCartierTotalPrimitive C E σ k,
        originalPointCartierTotalPrimitive_mem C E σ k⟩ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointCartierConeTerm,map_add]
  simp only [← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_snd_v,
    CochainComplex.mappingCone.inr_f_snd_v,
    ModuleCat.zero_apply,ModuleCat.id_apply,zero_add]

/-- The actual cone triangle boundary has coefficient MINUS ONE.
No sign is absorbed into the point vector or a selected quasi-isomorphism. -/
private theorem originalPointCartierConeTerm_triangle (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((totG ℂ C.dimension (originalPointPolyData C σ)
      (allSlots _) (allSlots_ok _)).complex.shiftFunctorObjXIso
        1 ((C.dimension : ℤ)-1) C.dimension (by omega)).hom
      ((CochainComplex.mappingCone.triangle
        (originalPointCartierDualTotalArrow C E σ)).mor₃.f
          ((C.dimension : ℤ)-1) (originalPointCartierConeTerm C E σ k)) =
      -originalPointCurveTotalRepresentative C E σ k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointCartierConeTerm,map_add]
  simp only [← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_triangle_mor₃_f,
    CochainComplex.mappingCone.inr_f_triangle_mor₃_f,
    ModuleCat.zero_apply,add_zero,Preadditive.neg_comp,
    Iso.inv_hom_id,ModuleCat.neg_apply,ModuleCat.id_apply]

/-! SAME κ ON THE ACTUAL CONTAINING AFFINE CHART.
The source coefficients below are not an independently chosen complex S3B.
They are the original arithmetic section matrices through originalToPolynomial.
The homogeneous Xi powers disappear only under the literal Xi=1 chart map. -/
private abbrev originalPointAffineRing :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  MvPolynomial (Fin C.dimension) ℂ

private def originalPointAffineDehom (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCoefficientRing C →+* originalPointAffineRing C :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.insertNth (originalPointChart C E σ k) 1 MvPolynomial.X)

private def originalPointAffineEquations (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin C.dimension → originalPointAffineRing C :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointAffineDehom C E σ k ∘ originalPointEquations C E σ k

private theorem originalPointAffineEquations_apply (k : J) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineEquations C E σ k r =
      MvPolynomial.X r - MvPolynomial.C (originalPointCoordinates C E σ k r) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp [originalPointAffineEquations,originalPointAffineDehom,
    originalPointEquations,Fin.insertNth_apply_succAbove]

/-- Prescribed original projection scalar, BEFORE point evaluation. -/
private abbrev originalPointAffineScalar (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalToPolynomial C₀ σ (originalPointChart C E σ k)).hom

private theorem originalPointAffineScalar_flat (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineScalar C E σ k).Flat := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let A := originalChartRing C₀ i
  letI : Algebra (𝓞 K) A := (standardChartScalar (𝓞 K) C.dimension i).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  letI := Algebra.TensorProduct.rightAlgebra (R := 𝓞 K) (A := ℂ) (B := A)
  have hi : (Algebra.TensorProduct.includeRight : A →ₐ[𝓞 K] ℂ ⊗[𝓞 K] A).toRingHom.Flat := by
    change (algebraMap A (ℂ ⊗[𝓞 K] A)).Flat
    exact RingHom.Flat.isStableUnderBaseChange (𝓞 K) ℂ A (ℂ ⊗[𝓞 K] A)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hp := hi.comp (RingHom.Flat.of_bijective
    (complexProjectiveAmbientChartSectionRingEquiv C₀ σ i).bijective)
  have hρ : (originalPointAffineScalar C E σ k) =
      (complexProjectiveAmbientPolynomialAlgEquiv C₀ σ i).symm.toRingEquiv.toRingHom.comp
        ((complexProjectiveAmbientChartSectionRingEquiv C₀ σ i).toRingHom.comp
          (Algebra.TensorProduct.includeRight : A →ₐ[𝓞 K] ℂ ⊗[𝓞 K] A).toRingHom) := by
    rw [← ComplexFibreChartIdealExtension.ambientProjection_factor]
    rfl
  rw [hρ]
  exact hp.comp (RingHom.Flat.of_bijective
    (complexProjectiveAmbientPolynomialAlgEquiv C₀ σ i).symm.bijective)

/-- Exact original all-column section resolution, extended along the actual
ambient projection. No new complex S3B choices occur. -/
private def originalPointAffineSourceResolution (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ProjectiveResolution
      ((ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).obj
        (ModuleCat.of
          Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension
            (originalPointChart C E σ k))
          Γ(GX,standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let ρ := originalPointAffineScalar C E σ k
  let F := ModuleCat.extendScalars ρ
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (originalPointAffineScalar_flat C E σ k)
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj ρ)
  exact F.mapProjectiveResolution
    (s3bAffineSectionResolution (𝓞 K) C.dimension GX
      (standardOpen (𝓞 K) C.dimension i)
      (standardOpen_isAffine (𝓞 K) C.dimension i) i le_rfl)

/-- The original normalized chart basis, not a basis of the quotient or of
cohomology. It is used only to spell out the already constructed κ columns. -/
private def originalPointAffineSourceBasis (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Module.Basis (Fin (originalRank C n))
      Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension
        (originalPointChart C E σ k))
      Γ(resolutionTerm (𝓞 K) C.dimension GX n,
        standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Pi.basisFun _ _).map
    (twistSumSectionEquiv
      (fun _ : Fin (originalRank C n) => -(originalDegree C n : ℤ))
      (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      (originalPointChart C E σ k) le_rfl).symm

private theorem originalPointAffineSourceBasis_apply (k : J) (n : ℕ)
    (a : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineSourceBasis C E σ k n a =
      originalResolutionFrame C E σ k n a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointAffineSourceBasis,Module.Basis.map_apply]
  apply (twistSumSectionEquiv
    (fun _ : Fin (originalRank C n) => -(originalDegree C n : ℤ))
    (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
    (originalPointChart C E σ k) le_rfl).injective
  simp [originalResolutionFrame,twistSumSectionEquiv]

private def originalPointAffineKappaColumn (k : J) (n : ℕ)
    (a : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (originalPointAffineRing C) C.dimension n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTermMap (originalPointAffineDehom C E σ k) C.dimension n
    (originalPointKappaColumn C E σ k n a)

/-- Literal dehomogenization preserves every actual κ chain equation. -/
private theorem originalPointAffineKappaColumn_chain (k : J) (n : ℕ)
    (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointAffineEquations C E σ k) n
      (originalPointAffineKappaColumn C E σ k (n+1) a) =
      ∑ b, originalPointAffineDehom C E σ k
        (originalPointPolynomialMatrix C σ n b a) •
          originalPointAffineKappaColumn C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg
    (originalPointTermMap (originalPointAffineDehom C E σ k) C.dimension n)
    (originalPointKappaColumn_chain C E σ k n a)
  simpa only [originalPointAffineKappaColumn,originalPointAffineEquations,
    originalPointTermMap_differential,map_sum,originalPointTermMap_smul] using h

/-- The SAME augmentation has the original α coefficients; no residue
normalization is inserted when passing from homogeneous to affine terms. -/
private theorem originalPointAffineKappaColumn_zero (k : J)
    (a : Fin (originalRank C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationZeroEquiv (originalPointAffineRing C) C.dimension
      (originalPointAffineKappaColumn C E σ k 0 a) =
      MvPolynomial.C (originalPointAlpha C E σ k a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointAffineKappaColumn,originalPointKappaColumn_zero]
  rw [originalPointTermMap_zero_equiv]
  simp [originalPointKappaZero,originalPointAffineDehom]


/-! Universal chart readback of the SAME arithmetic matrix.  This equality
is before point evaluation; therefore it can be used in ProjectiveResolution.Hom. -/
private def originalPointAffineDehomSection (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    DehomogeneousPolynomial (𝓞 K) C.dimension (originalPointChart C E σ k) →+*
      originalPointAffineRing C :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((σ.comp (algebraMap (𝓞 K) K)).comp
      (RingEquiv.ofBijective (constants (𝓞 K) C.dimension)
        (constants_bijective (𝓞 K) C.dimension)).symm.toRingHom))
    (fun v => Fin.insertNth (originalPointChart C E σ k) 1 MvPolynomial.X v.val)

private theorem originalPointAffineDehomSection_section (k : J)
    (s : Γ(space (𝓞 K) C.dimension,
      standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineDehomSection C E σ k
      (projectiveDehomogenize (𝓞 K) C.dimension (originalPointChart C E σ k)
        (basicSectionRingEquiv (𝓞 K) C.dimension
          (MvPolynomial.X (originalPointChart C E σ k))
          (coordinate_mem (𝓞 K) C.dimension (originalPointChart C E σ k)) one_pos s)) =
      originalPointAffineScalar C E σ k s := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
  let e := projectiveOriginalScalarPolynomialAlgEquiv (𝓞 K) C.dimension i
  let λ := (originalPointAffineDehomSection C E σ k).comp
    ((projectiveDehomogenize (𝓞 K) C.dimension i).comp
      (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
        (coordinate_mem (𝓞 K) C.dimension i) one_pos).toRingHom)
  have hh : λ.comp e.toRingHom = (originalPointAffineScalar C E σ k).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change λ (e (MvPolynomial.C r)) = originalPointAffineScalar C E σ k (e (MvPolynomial.C r))
      rw [e.commutes]
      change originalPointAffineDehomSection C E σ k
        (projectiveDehomogenize (𝓞 K) C.dimension i
          (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
            (coordinate_mem (𝓞 K) C.dimension i) one_pos
            (standardChartScalar (𝓞 K) C.dimension i r))) = _
      rw [basicSectionRingEquiv_standardChartScalar, projectiveDehomogenize_scalar]
      simpa [originalPointAffineDehomSection, originalPointAffineScalar,
        originalScalarMap] using (originalToPolynomial_scalar C₀ σ i r).symm
    · intro v
      change λ (e (MvPolynomial.X v)) = originalPointAffineScalar C E σ k (e (MvPolynomial.X v))
      rw [projectiveOriginalScalarPolynomialAlgEquiv_X]
      change originalPointAffineDehomSection C E σ k
        (projectiveDehomogenize (𝓞 K) C.dimension i
          (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
            (coordinate_mem (𝓞 K) C.dimension i) one_pos
            (coordinateSection (𝓞 K) C.dimension i v.val))) = _
      rw [basicSectionRingEquiv_coordinateSection, projectiveDehomogenize_coordinate]
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq v.property
      change Fin.insertNth i 1 MvPolynomial.X v.val =
        originalPointAffineScalar C E σ k (coordinateSection (𝓞 K) C.dimension i v.val)
      rw [← hr,Fin.insertNth_apply_succAbove]
      exact (originalToPolynomial_coordinate C₀ σ i r).symm
  obtain ⟨p, rfl⟩ := e.surjective s
  exact RingHom.congr_fun hh p

private theorem originalPointAffineDehomSection_polynomial (k : J)
    (p : MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineDehomSection C E σ k
      (projectiveDehomEval (𝓞 K) C.dimension (originalPointChart C E σ k) p) =
      originalPointAffineDehom C E σ k
        (MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K)) p) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hh : (originalPointAffineDehomSection C E σ k).comp
      (projectiveDehomEval (𝓞 K) C.dimension (originalPointChart C E σ k)) =
      (originalPointAffineDehom C E σ k).comp
        (MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [originalPointAffineDehomSection,originalPointAffineDehom,projectiveDehomEval]
    · intro v
      refine Fin.succAboveCases (originalPointChart C E σ k) ?_ (fun r => ?_) v
      · simp [projectiveDehomEval,projectiveDehomVariable,originalPointAffineDehom]
      · simp [projectiveDehomEval,projectiveDehomVariable,
          originalPointAffineDehomSection,originalPointAffineDehom,Fin.succAbove_ne]
  exact RingHom.congr_fun hh p

/-- The affine κ equation is for the actual original section differential,
not a matrix known only to have the same values at the point. -/
private theorem originalPointAffineDehom_matrix (k : J) (n : ℕ)
    (b : Fin (originalRank C n)) (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineDehom C E σ k (originalPointPolynomialMatrix C σ n b a) =
      originalPointAffineScalar C E σ k
        (originalDifferentialChartCoefficient C E σ k n b a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointPolynomialMatrix_map,← originalPointAffineDehomSection_polynomial,
    ← originalDifferential_dehom,originalPointAffineDehomSection_section]

/-- The affine coordinate translation has its prescribed inverse. -/
private def originalPointAffineTranslation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineRing C ≃ₐ[ℂ] originalPointAffineRing C :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun r => MvPolynomial.X r +
      MvPolynomial.C (originalPointCoordinates C E σ k r))
    (MvPolynomial.aeval fun r => MvPolynomial.X r -
      MvPolynomial.C (originalPointCoordinates C E σ k r))
    (by apply MvPolynomial.algHom_ext; intro r; simp)
    (by apply MvPolynomial.algHom_ext; intro r; simp)

private theorem originalPointAffineTranslation_equation (k : J) (r : Fin C.dimension) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineTranslation C E σ k (originalPointAffineEquations C E σ k r) =
      MvPolynomial.X r := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointAffineEquations_apply]
  simp [originalPointAffineTranslation]

private theorem originalPointAffineVariables_regular :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ n (hn : n ≤ C.dimension),
    RegularEquationFamily n (fun r : Fin n =>
      (MvPolynomial.X ⟨r.val,lt_of_lt_of_le r.isLt hn⟩ : originalPointAffineRing C)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro n
  induction n with
  | zero => intro hn; trivial
  | succ n ih =>
    intro hn
    refine ⟨by simpa using ih (Nat.le_of_succ_le hn), ?_⟩
    let v : Fin n → Fin C.dimension := fun r =>
      ⟨r.val,lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hn)⟩
    let x : Fin C.dimension := ⟨n,hn⟩
    change ∀ b : originalPointAffineRing C,
      b * MvPolynomial.X x ∈ Ideal.span (Set.range (fun r => MvPolynomial.X (v r))) →
        b ∈ Ideal.span (Set.range (fun r => MvPolynomial.X (v r)))
    have hset : Set.range (fun r => (MvPolynomial.X (v r) : originalPointAffineRing C)) =
        MvPolynomial.X '' Set.range v := by rw [Set.image_range]; rfl
    intro b hb
    rw [hset,MvPolynomial.mem_ideal_span_X_image] at hb ⊢
    intro m hm
    have hms : m+Finsupp.single x 1 ∈ (b*MvPolynomial.X x).support := by
      rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul_X]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨z,⟨r,rfl⟩,hz⟩ := hb _ hms
    refine ⟨v r,⟨r,rfl⟩,?_⟩
    have hne : x ≠ v r := by intro h; have hv := congrArg Fin.val h; dsimp [x,v] at hv; omega
    simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne hne,add_zero] using hz

/-- Regularity of precisely Xr−a_r on the containing chart. -/
private theorem originalPointAffineEquations_regular (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RegularEquationFamily C.dimension (originalPointAffineEquations C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hpref : ∀ n (hn : n ≤ C.dimension),
      RegularEquationFamily n (fun r : Fin n =>
        originalPointAffineEquations C E σ k ⟨r.val,lt_of_lt_of_le r.isLt hn⟩) := by
    intro n
    induction n with
    | zero => intro hn; trivial
    | succ n ih =>
      intro hn
      refine ⟨by simpa using ih (Nat.le_of_succ_le hn), ?_⟩
      let e := (originalPointAffineTranslation C E σ k).toRingEquiv
      let f : Fin n → originalPointAffineRing C := fun r =>
        originalPointAffineEquations C E σ k
          ⟨r.val,lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hn)⟩
      let g : Fin n → originalPointAffineRing C := fun r =>
        MvPolynomial.X ⟨r.val,lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hn)⟩
      have hmap : (Ideal.span (Set.range f)).map e.toRingHom = Ideal.span (Set.range g) := by
        rw [Ideal.map_span,← Set.range_comp]
        congr 1
        funext r
        exact originalPointAffineTranslation_equation C E σ k _
      intro b hb
      apply (Ideal.apply_mem_of_equiv_iff (f := e)).mp
      rw [hmap]
      apply (originalPointAffineVariables_regular C (n+1) hn).2
      have h := Ideal.mem_map_of_mem e.toRingHom hb
      rw [hmap,map_mul,originalPointAffineTranslation_equation] at h
      exact h
  simpa using hpref C.dimension le_rfl

private abbrev originalPointAffineIdeal (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Ideal.span (Set.range (originalPointAffineEquations C E σ k))
private abbrev originalPointAffineQuotient (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointAffineRing C ⧸ originalPointAffineIdeal C E σ k

/-- Every affine polynomial reduces to its value at the SAME original point.
This is a generator calculation in the actual linear-equation quotient;
no Nullstellensatz or replacement point is used. -/
private theorem originalPointAffineQuotient_eval (k : J) (p : originalPointAffineRing C) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Ideal.Quotient.mk (originalPointAffineIdeal C E σ k) p =
      Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
        (MvPolynomial.C ((MvPolynomial.aeval (originalPointCoordinates C E σ k)) p)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let π := Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
  have hh : π = (π.comp MvPolynomial.C).comp
      (MvPolynomial.aeval (originalPointCoordinates C E σ k)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro r
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← originalPointAffineEquations_apply]
      exact Ideal.subset_span ⟨r,rfl⟩
  exact RingHom.congr_fun hh p

/-- The target resolution is the retained equation resolution, with the
actual affine family and the just-proved regularity. -/
private def originalPointAffineTargetResolution (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationChainProjectiveResolution (originalPointAffineEquations C E σ k)
    (originalPointAffineEquations_regular C E σ k)

open scoped TensorProduct ChangeOfRings

/-- Same original chart basis after the actual projection scalar extension. -/
private def originalPointAffineBaseChangedBasis (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Module.Basis (Fin (originalRank C n)) (originalPointAffineRing C)
      ((originalPointAffineSourceResolution C E σ k).complex.X n) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointAffineScalar C E σ k).toAlgebra
  exact (originalPointAffineSourceBasis C E σ k n).baseChange (originalPointAffineRing C)

/-- κ is the already constructed homogeneous comparison, on precisely the
base-changed original S3B module. Its values are not chosen by trace. -/
private def originalPointAffineKappaTerm (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineSourceResolution C E σ k).complex.X n ⟶
      (originalPointAffineTargetResolution C E σ k).complex.X n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom ((originalPointAffineBaseChangedBasis C E σ k n).constr
    (originalPointAffineRing C) (originalPointAffineKappaColumn C E σ k n))

private theorem originalPointAffineKappaTerm_basis (k : J) (n : ℕ)
    (a : Fin (originalRank C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineKappaTerm C E σ k n
      (originalPointAffineBaseChangedBasis C E σ k n a) =
      originalPointAffineKappaColumn C E σ k n a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointAffineBaseChangedBasis C E σ k n).constr_basis _ _ a

private theorem originalPointAffineSourceDifferential_basis (k : J) (n : ℕ)
    (a : Fin (originalRank C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineSourceResolution C E σ k).complex.d (n+1) n
      (originalPointAffineBaseChangedBasis C E σ k (n+1) a) =
      ∑ b, originalPointAffineScalar C E σ k
        (originalDifferentialChartCoefficient C E σ k n b a) •
          originalPointAffineBaseChangedBasis C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointAffineScalar C E σ k).toAlgebra
  change (ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).map
    ((s3bAffineSectionResolution (𝓞 K) C.dimension GX
      (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      (standardOpen_isAffine (𝓞 K) C.dimension (originalPointChart C E σ k))
      (originalPointChart C E σ k) le_rfl).complex.d (n+1) n)
        ((1 : originalPointAffineRing C) ⊗ₜ
          originalPointAffineSourceBasis C E σ k (n+1) a) = _
  rw [ModuleCat.ExtendScalars.map_tmul,s3bAffineSectionResolution_d_apply,
    originalPointAffineSourceBasis_apply,originalDifferential_frame]
  simp only [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [originalPointAffineBaseChangedBasis,Module.Basis.baseChange_apply,
    originalPointAffineSourceBasis_apply]
  change (1 : originalPointAffineRing C) ⊗ₜ
    ((originalDifferentialChartCoefficient C E σ k n b a) •
      originalResolutionFrame C E σ k n b) = _
  rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul']
  simp

private theorem originalPointAffineKappaTerm_chain (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineKappaTerm C E σ k (n+1) ≫
      (originalPointAffineTargetResolution C E σ k).complex.d (n+1) n =
    (originalPointAffineSourceResolution C E σ k).complex.d (n+1) n ≫
      originalPointAffineKappaTerm C E σ k n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply (originalPointAffineBaseChangedBasis C E σ k (n+1)).ext
  intro a
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,
    originalPointAffineKappaTerm_basis,originalPointAffineTargetResolution,
    equationChainProjectiveResolution,equationChainComplex_d]
  rw [originalPointAffineKappaColumn_chain,originalPointAffineSourceDifferential_basis]
  simp only [map_sum,map_smul,originalPointAffineKappaTerm_basis]
  simp_rw [originalPointAffineDehom_matrix]

/-- The literal chain map on the actual extended affine resolution. -/
private def originalPointAffineKappaChain (k : J) :
    (originalPointAffineSourceResolution C E σ k).complex ⟶
      (originalPointAffineTargetResolution C E σ k).complex where
  f := originalPointAffineKappaTerm C E σ k
  comm' n m _ := by
    by_cases h : n = m+1
    · subst n; exact originalPointAffineKappaTerm_chain C E σ k m
    · rw [HomologicalComplex.shape _ n m (by simpa [eq_comm] using h),
        HomologicalComplex.shape _ n m (by simpa [eq_comm] using h)]
      simp

/-- Literal original section evaluation, landing in the actual equation
quotient by the constant inclusion. The linearity square uses the proved
originalToPolynomial / original point square. -/
private def originalPointAffineSectionEvaluation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ModuleCat.of
      Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      Γ(GX,standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) ⟶
    (ModuleCat.restrictScalars (originalPointAffineScalar C E σ k)).obj
      (equationSyzygy (originalPointAffineEquations C E σ k) 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom
    { toFun := fun s => Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
        (MvPolynomial.C (originalPointScalar C E σ k s))
      map_add' := by intro x y; simp only [map_add]
      map_smul' := by
        intro r s
        change Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
          (MvPolynomial.C (originalPointScalar C E σ k
            ((C.embedding.app (standardOpen (𝓞 K) C.dimension
              (originalPointChart C E σ k))) r * s))) =
          Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
            (originalPointAffineScalar C E σ k r) *
          Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
            (MvPolynomial.C (originalPointScalar C E σ k s))
        rw [map_mul,map_mul,map_mul,
          ← originalPointAmbientEval_native,
          originalPointAffineQuotient_eval C E σ k (originalPointAffineScalar C E σ k r)]
        rfl }

/-- The actual degree-zero arrow O_curve→O_point, on this original affine
presentation, extended along the actual ambient projection. -/
private def originalPointAffineAugmentationMap (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).obj
      (ModuleCat.of
        Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
        Γ(GX,standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))) ⟶
    equationSyzygy (originalPointAffineEquations C E σ k) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (originalPointAffineScalar C E σ k) (originalPointAffineSectionEvaluation C E σ k)

private theorem originalPointAffineKappaChain_augmentation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineKappaChain C E σ k).f 0 ≫
      (originalPointAffineTargetResolution C E σ k).π.f 0 =
    (originalPointAffineSourceResolution C E σ k).π.f 0 ≫
      originalPointAffineAugmentationMap C E σ k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointAffineScalar C E σ k).toAlgebra
  apply ModuleCat.hom_ext
  apply (originalPointAffineBaseChangedBasis C E σ k 0).ext
  intro a
  change equationAugmentation (originalPointAffineEquations C E σ k)
      (originalPointAffineKappaTerm C E σ k 0
        (originalPointAffineBaseChangedBasis C E σ k 0 a)) = _
  rw [originalPointAffineKappaTerm_basis]
  change Ideal.Quotient.mk (originalPointAffineIdeal C E σ k)
      (equationZeroEquiv (originalPointAffineRing C) C.dimension
        (originalPointAffineKappaColumn C E σ k 0 a)) = _
  rw [originalPointAffineKappaColumn_zero]
  change _ = originalPointAffineAugmentationMap C E σ k
    ((1 : originalPointAffineRing C) ⊗ₜ
      ((resolutionπ (𝓞 K) C.dimension GX 0).app _
        (originalPointAffineSourceBasis C E σ k 0 a)))
  rw [originalPointAffineSourceBasis_apply]
  simp only [originalPointAffineAugmentationMap,
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul,ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.evalAt_apply,
    one_smul,originalPointAffineSectionEvaluation,ModuleCat.ofHom_apply]
  rfl

/-- The required augmentation-preserving ProjectiveResolution.Hom is now
THIS κ, not ProjectiveResolution.lift chosen without its coefficient readback. -/
private def originalPointAffineKappaHom (k : J) :
    ProjectiveResolution.Hom (originalPointAffineSourceResolution C E σ k)
      (originalPointAffineTargetResolution C E σ k)
      (originalPointAffineAugmentationMap C E σ k) where
  hom := originalPointAffineKappaChain C E σ k
  hom_f_zero_comp_π_f_zero := by
    simpa using originalPointAffineKappaChain_augmentation C E σ k

/-- Only augmentation-preserving comparisons can replace the displayed κ.
The original map on the quotient is held fixed in this actual call. -/
private def originalPointAffineKappa_liftHomotopy (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Homotopy (originalPointAffineKappaHom C E σ k).hom
      (ProjectiveResolution.lift (originalPointAffineAugmentationMap C E σ k)
        (originalPointAffineSourceResolution C E σ k)
        (originalPointAffineTargetResolution C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ProjectiveResolution.liftHomotopy (originalPointAffineAugmentationMap C E σ k)
    _ _ (originalPointAffineKappaHom C E σ k).hom_comp_π
    (by simp)

/-- Literal global-to-affine source naturality. This is degree-zero pullback
of the actual point class; it does NOT by itself identify a Cartier boundary. -/
private theorem originalPointAffineKappa_extMk (k : J)
    (φ : (originalPointAffineTargetResolution C E σ k).complex.X C.dimension ⟶
      ModuleCat.of (originalPointAffineRing C) (originalPointAffineRing C)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CategoryTheory.Abelian.Ext.mk₀ (originalPointAffineAugmentationMap C E σ k)).comp
      ((originalPointAffineTargetResolution C E σ k).extMk φ (C.dimension+1) rfl
        (equationChainProjectiveResolution_top_closed _ _ φ.hom)) (Nat.zero_add _) =
    (originalPointAffineSourceResolution C E σ k).extMk
      ((originalPointAffineKappaHom C E σ k).hom.f C.dimension ≫ φ)
      (C.dimension+1) rfl
      (by simp [← (originalPointAffineKappaHom C E σ k).hom.comm_assoc,
        equationChainProjectiveResolution_top_closed]) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ProjectiveResolution.mk₀_comp_extMk φ (C.dimension+1) rfl
    (equationChainProjectiveResolution_top_closed _ _ φ.hom)
    (originalPointAffineKappaHom C E σ k)

/-- The exact top chart exponent coming from the retained Laurent formula.
It is a natural number determined by the original chart, not a free sign. -/
private def originalPointLaurentTopExponent (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℕ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (∑ v ∈ (Finset.univ \ {originalPointChart C E σ k}), v.val) +
    C.dimension + C.dimension.choose 2

private theorem originalPointLaurentTop_minor (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let hI : (Finset.univ \ {originalPointChart C E σ k}).card = C.dimension := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl) simp
    (Matrix.of fun r t : Fin C.dimension =>
      pointColumn (originalPointChart C E σ k) (originalPointCoordinates C E σ k)
        ((Finset.univ \ {originalPointChart C E σ k}).orderEmbOfFin hI t)
        (Pi.basisFun ℂ (Fin C.dimension) r)) = 1 := by
  dsimp only
  have he : (Finset.univ \ {originalPointChart C E σ k}).orderEmbOfFin
      (show (Finset.univ \ {originalPointChart C E σ k}).card = C.dimension by simp) =
      Fin.succAboveOrderEmb (originalPointChart C E σ k) := by
    exact Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb _
  rw [he]
  ext r t
  simp [pointColumn,Pi.basisFun_apply,Fin.succAbove_right_injective,
    Fin.succAbove_ne,Matrix.one_apply,eq_comm]

/-- The top affine coefficient of the SAME global Laurent point cycle.
The retained recursive top generator is used, with its exact sign. -/
private theorem originalPointLaurentTop_singleton (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointLaurentComponent (originalPointChart C E σ k)
      (originalPointCoordinates C E σ k) C.dimension {originalPointChart C E σ k}
      (equationTopGenerator ℂ C.dimension) =
    Finsupp.single (inverseOpenExponent {originalPointChart C E σ k})
      ((-1 : ℂ) ^ originalPointLaurentTopExponent C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [pointLaurentComponent_apply _ _ _ _ (by simp),pointTopExteriorCoefficient]
  rw [originalPointLaurentTop_minor,Matrix.det_one,mul_one]
  rfl

/-- Native affine coefficient after removing exactly the Xi^(-1) twist frame.
No Laurent evaluation at a zero non-denominator coordinate is attempted. -/
private def originalPointAffineTopHom (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationHomTerm (originalPointAffineRing C) C.dimension C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((-1 : originalPointAffineRing C) ^ originalPointLaurentTopExponent C E σ k) •
    (equationTopHomEquiv (originalPointAffineRing C) C.dimension).symm 1

private theorem originalPointAffineTopHom_generator (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineTopHom C E σ k
      (equationTopGenerator (originalPointAffineRing C) C.dimension) =
      (-1 : originalPointAffineRing C) ^ originalPointLaurentTopExponent C E σ k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp [originalPointAffineTopHom,equationTopHomEquiv]

/-- Actual κ pullback of that specified local point cochain.  It is a
closed degree-N cochain on the original curve resolution, but its affine
Ext class is zero; we do not confuse this with the global curve H1 class. -/
private def originalPointAffineCurveTopHom (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointAffineKappaHom C E σ k).hom.f C.dimension ≫
    ModuleCat.ofHom (originalPointAffineTopHom C E σ k)

private theorem originalPointAffineCurveTopHom_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineSourceResolution C E σ k).complex.d (C.dimension+1) C.dimension ≫
      originalPointAffineCurveTopHom C E σ k = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointAffineCurveTopHom,← Category.assoc,
    ← (originalPointAffineKappaHom C E σ k).hom.comm]
  simp only [Category.assoc,equationChainProjectiveResolution_top_closed,Category.comp_zero]

/-- Actual homogeneous H on the SAME affine point equations. -/
private def originalPointAffineHColumn (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm (originalPointAffineRing C) C.dimension (n+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTermMap (originalPointAffineDehom C E σ k) C.dimension (n+1)
    (originalPointCartierH C E σ k n a)

private theorem originalPointAffineHColumn_succ (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointAffineEquations C E σ k) (n+1)
      (originalPointAffineHColumn C E σ k (n+1) a) =
    (∑ b, originalPointAffineDehom C E σ k
        (originalCommonRightPolynomial C E σ (n+1) b a) •
      originalPointAffineKappaColumn C E σ k (n+1) b) -
    ∑ b, originalPointAffineDehom C E σ k
        (originalCommonPolynomialMatrix C E σ n b a) •
      originalPointAffineHColumn C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg
    (originalPointTermMap (originalPointAffineDehom C E σ k) C.dimension (n+1))
    (originalPointCartierH_succ C E σ k n a)
  simpa only [originalPointAffineHColumn,originalPointAffineKappaColumn,
    originalPointTermMap_differential,originalPointAffineEquations,map_sub,map_sum,
    originalPointTermMap_smul,originalPointCartierComposite] using h

/-- The original codimension equation is the only index transport. -/
private def originalPointAffineTopHomAtCodimension (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationHomTerm (originalPointAffineRing C) C.dimension (C.codimension+1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [C.codimension_add_one]
  exact originalPointAffineTopHom C E σ k

/-- Top-row identity BEFORE subtracting the primitive. In particular H_c^t y
alone is not called a cocycle. Its differential is the displayed r^t κ^t y. -/
private theorem originalPointAffineH_top_differential (k : J)
    (a : Fin (originalCommonRank C E (C.codimension+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ b, originalPointAffineDehom C E σ k
        (originalCommonPolynomialMatrix C E σ C.codimension b a) *
      originalPointAffineTopHomAtCodimension C E σ k
        (originalPointAffineHColumn C E σ k C.codimension b)) =
    ∑ b, originalPointAffineDehom C E σ k
        (originalCommonRightPolynomial C E σ (C.codimension+1) b a) *
      originalPointAffineTopHomAtCodimension C E σ k
        (originalPointAffineKappaColumn C E σ k (C.codimension+1) b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hN := C.codimension_add_one
  have h := originalPointAffineHColumn_succ C E σ k C.codimension a
  have hz : equationDifferential (originalPointAffineEquations C E σ k)
      (C.codimension+1) (originalPointAffineHColumn C E σ k (C.codimension+1) a) = 0 := by
    letI := equationTerm_subsingleton (originalPointAffineRing C) C.dimension
      (C.codimension+1+1) (by omega)
    rw [Subsingleton.elim (originalPointAffineHColumn C E σ k (C.codimension+1) a) 0,map_zero]
  rw [hz] at h
  have he : (∑ b, originalPointAffineDehom C E σ k
        (originalCommonPolynomialMatrix C E σ C.codimension b a) •
      originalPointAffineHColumn C E σ k C.codimension b) =
    ∑ b, originalPointAffineDehom C E σ k
        (originalCommonRightPolynomial C E σ (C.codimension+1) b a) •
      originalPointAffineKappaColumn C E σ k (C.codimension+1) b :=
    (sub_eq_zero.mp h.symm).symm
  have hp := congrArg (originalPointAffineTopHomAtCodimension C E σ k) he
  simpa only [map_sum,map_smul,smul_eq_mul] using hp

/-- The mandatory second summand is the original common right map, not a
separately framed multiplication. Here u is an actual primitive, not a
residue normalization; its existence on the local curve row is separate. -/
private def originalPointAffineCorrectedCoefficient (k : J)
    (u : Fin (originalRank C C.codimension) → originalPointAffineRing C)
    (b : Fin (originalCommonRank C E C.codimension)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineRing C :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointAffineTopHomAtCodimension C E σ k
      (originalPointAffineHColumn C E σ k C.codimension b) -
    ∑ t, originalPointAffineDehom C E σ k
      (originalCommonRightPolynomial C E σ C.codimension t b) * u t

/-- Exact raw Hom closedness. The sign is MINUS because raw d_P^t u=κ^t y;
under totG's degree-c horizontal sign -1 this is D_P u=-κ^t y. -/
private theorem originalPointAffineCorrectedCoefficient_closed (k : J)
    (u : Fin (originalRank C C.codimension) → originalPointAffineRing C)
    (hu : ∀ a : Fin (originalRank C (C.codimension+1)),
      (∑ b, originalPointAffineDehom C E σ k
          (originalPointPolynomialMatrix C σ C.codimension b a) * u b) =
        originalPointAffineTopHomAtCodimension C E σ k
          (originalPointAffineKappaColumn C E σ k (C.codimension+1) a))
    (a : Fin (originalCommonRank C E (C.codimension+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (∑ b, originalPointAffineDehom C E σ k
        (originalCommonPolynomialMatrix C E σ C.codimension b a) *
      originalPointAffineCorrectedCoefficient C E σ k u b) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointAffineCorrectedCoefficient,mul_sub,Finset.sum_sub_distrib]
  rw [originalPointAffineH_top_differential]
  apply sub_eq_zero.mpr
  simp_rw [← hu,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ b, ∑ t, originalPointAffineDehom C E σ k
        (originalCommonRightPolynomial C E σ (C.codimension+1) t a) *
        (originalPointAffineDehom C E σ k
          (originalPointPolynomialMatrix C σ C.codimension b t) * u b)) =
      ∑ b, originalPointAffineDehom C E σ k
        (∑ t, originalPointPolynomialMatrix C σ C.codimension b t *
          originalCommonRightPolynomial C E σ (C.codimension+1) t a) * u b := by
      simp only [map_sum,map_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ = ∑ b, originalPointAffineDehom C E σ k
        (∑ t, originalCommonRightPolynomial C E σ C.codimension b t *
          originalCommonPolynomialMatrix C E σ C.codimension t a) * u b := by
      simp_rw [originalCommonRightPolynomial_chain]
    _ = _ := by
      simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro t ht
      ring

/-- Universal coefficient readback for the SAME common map. -/
private theorem originalPointTwistPolynomial_dehom (k : J) {r s d e : ℕ}
    (u : twistSum (𝓞 K) C.dimension (fun _ : Fin r => -(d : ℤ)) ⟶
      twistSum (𝓞 K) C.dimension (fun _ : Fin s => -(e : ℤ)))
    (b : Fin s) (a : Fin r) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineDehom C E σ k (originalPointTwistPolynomial C σ u b a) =
      originalPointAffineScalar C E σ k (originalPointTwistCoefficient C E σ k u b a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let p : MvPolynomial (Fin (C.dimension+1)) (𝓞 K) :=
    Finsupp.comapDomain (ArithCoh.PNCoh.expHom C.dimension)
      (twistSumMat (𝓞 K) C.dimension u b a) ArithCoh.PNCoh.expHom_injective.injOn
  have hp : ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension p =
      toLaurentAlg (twistSumMat (𝓞 K) C.dimension u b a) := by
    apply Finsupp.mapDomain_comapDomain (ArithCoh.PNCoh.expHom C.dimension)
      ArithCoh.PNCoh.expHom_injective
    intro α hα
    have hpos := (twistSumMat_poly
      (by have h := C.codimension_add_one; omega) u b a α hα).1
    refine ⟨Finsupp.equivFunOnFinite.symm (fun v => (α v).toNat), ?_⟩
    ext v
    exact Int.toNat_of_nonneg (hpos v)
  let uX : (Localization.Away (MvPolynomial.X i :
      MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ :=
    ArithCoh.PN.frameUnit (show (MvPolynomial.X i :
      MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) = MvPolynomial.X i * 1 by simp)
  have hloc : ArithCoh.PN.secToLoc (coordinate_mem (𝓞 K) C.dimension i) one_pos
      (originalPointTwistCoefficient C E σ k u b a) *
      ((uX ^ ((d : ℤ)-e) : (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ) :
        Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (C.dimension+1)) (𝓞 K))) =
      algebraMap _ _ p := by
    have hs : chartSigma (twistSumEntry (𝓞 K) C.dimension u b a) i =
        ArithCoh.PNCoh.polyToL (𝓞 K) C.dimension p := by
      rw [chartSigma_eq _ i 0]
      exact hp.symm
    apply (show Function.Injective
      (show Localization.Away (MvPolynomial.X i :
          MvPolynomial (Fin (C.dimension+1)) (𝓞 K)) →+* LR (𝓞 K) C.dimension from
        by simpa only [Xprod, Finset.prod_singleton] using
          (ArithCoh.PNCoh.ell (R := 𝓞 K) ({i} : Finset (Fin (C.dimension+1))))) from
      by simpa only [Xprod, Finset.prod_singleton] using
        (ArithCoh.PNCoh.ell_injective (R := 𝓞 K) ({i} : Finset (Fin (C.dimension+1)))))
    simpa [chartSigma, Λ_apply, sectionEquiv_val, frameN, Xprod, stdInter,
      chartQuot, LinearEquiv.apply_symm_apply, twistRes_twistRes, twistRes_refl,
      twistSumEntry, originalPointTwistCoefficient, originalPointTwistFrame,
      modules_comp_app, i, uX, ArithCoh.PNCoh.ell_algebraMap] using hs
  let η := projectiveDehomLift (𝓞 K) C.dimension i
  have hu : Units.map η.toMonoidHom uX = 1 := by
    apply Units.ext
    change η (algebraMap _ _ (MvPolynomial.X i)) = 1
    simp [η, projectiveDehomLift, IsLocalization.Away.lift_eq]
  have hz : η ((uX ^ ((d : ℤ)-e) :
      (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin (C.dimension+1)) (𝓞 K)))ˣ) :
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (C.dimension+1)) (𝓞 K))) = 1 := by
    change ((Units.map η.toMonoidHom (uX ^ _)) : DehomogeneousPolynomial (𝓞 K) C.dimension i) = 1
    rw [map_zpow, hu, one_zpow]
    rfl
  have hdehom := congrArg η hloc
  rw [map_mul, hz, mul_one] at hdehom
  have hd : projectiveDehomogenize (𝓞 K) C.dimension i
      (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
        (coordinate_mem (𝓞 K) C.dimension i) one_pos
        (originalPointTwistCoefficient C E σ k u b a)) =
      projectiveDehomEval (𝓞 K) C.dimension i p := by
    simpa only [projectiveDehomogenize, RingHom.comp_apply, ArithCoh.PN.secToLoc,
      ArithCoh.PN.secAwayG, basicSectionRingEquiv, η, projectiveDehomLift,
      IsLocalization.Away.lift_eq] using hdehom
  change originalPointAffineDehom C E σ k
    (MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K)) p) = _
  rw [← originalPointAffineDehomSection_polynomial,← hd,
    originalPointAffineDehomSection_section]


/-- The actual common ideal resolution, extended along exactly the scalar
used for P and κ. No fresh resolution of the ideal is selected. -/
private def originalPointAffineCommonResolution (k : J) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := originalPointChart C E σ k
  let ρ := originalPointAffineScalar C E σ k
  let F := ModuleCat.extendScalars ρ
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (originalPointAffineScalar_flat C E σ k)
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj ρ)
  exact F.mapProjectiveResolution
    (commonTwistSectionResolution (𝓞 K) C.dimension GI GX ιI
      (standardOpen (𝓞 K) C.dimension i)
      (standardOpen_isAffine (𝓞 K) C.dimension i) i le_rfl)

private def originalPointAffineCommonBasis (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Module.Basis (Fin (originalCommonRank C E n))
      Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension
        (originalPointChart C E σ k))
      Γ(commonTwistTerm (𝓞 K) C.dimension GI GX ιI n,
        standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Pi.basisFun _ _).map
    (twistSumSectionEquiv
      (fun _ : Fin (originalCommonRank C E n) => -(originalCommonDegree C E n : ℤ))
      (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      (originalPointChart C E σ k) le_rfl).symm

private theorem originalPointAffineCommonBasis_apply (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineCommonBasis C E σ k n a =
      originalPointTwistFrame C E σ k (originalCommonRank C E n)
        (originalCommonDegree C E n) a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointAffineCommonBasis,Module.Basis.map_apply]
  apply (twistSumSectionEquiv
    (fun _ : Fin (originalCommonRank C E n) => -(originalCommonDegree C E n : ℤ))
    (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
    (originalPointChart C E σ k) le_rfl).injective
  simp [originalPointTwistFrame,twistSumSectionEquiv]

private def originalPointAffineCommonBaseChangedBasis (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Module.Basis (Fin (originalCommonRank C E n)) (originalPointAffineRing C)
      ((originalPointAffineCommonResolution C E σ k).complex.X n) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointAffineScalar C E σ k).toAlgebra
  exact (originalPointAffineCommonBasis C E σ k n).baseChange (originalPointAffineRing C)

/-- The SAME common right map, not multiplication in an independently
chosen ideal trivialization. -/
private def originalPointAffineRight (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineCommonResolution C E σ k).complex ⟶
      (originalPointAffineSourceResolution C E σ k).complex :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).mapHomologicalComplex
    (ComplexShape.down ℕ)).map
      (commonTwistSectionRight (𝓞 K) C.dimension GI GX ιI
        (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)))

private theorem originalPointAffineRight_basis (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineRight C E σ k).f n
      (originalPointAffineCommonBaseChangedBasis C E σ k n a) =
    ∑ b, originalPointAffineDehom C E σ k
      (originalCommonRightPolynomial C E σ n b a) •
        originalPointAffineBaseChangedBasis C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointAffineScalar C E σ k).toAlgebra
  change (ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).map
    (s3bAffineSectionMap _ (originalCommonRight C E n))
      ((1 : originalPointAffineRing C) ⊗ₜ originalPointAffineCommonBasis C E σ k n a) = _
  rw [ModuleCat.ExtendScalars.map_tmul,originalPointAffineCommonBasis_apply]
  change (1 : originalPointAffineRing C) ⊗ₜ
    ((originalCommonRight C E n).app _
      (originalPointTwistFrame C E σ k _ _ a)) = _
  rw [originalPointTwist_frame,TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [originalPointAffineBaseChangedBasis,Module.Basis.baseChange_apply,
    originalPointAffineSourceBasis_apply,originalCommonRightPolynomial,
    originalPointTwistPolynomial_dehom]
  change (1 : originalPointAffineRing C) ⊗ₜ (_ • _) = _
  rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul']
  simp only [one_smul]
  rfl

private theorem originalPointAffineCommonDifferential_basis (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineCommonResolution C E σ k).complex.d (n+1) n
      (originalPointAffineCommonBaseChangedBasis C E σ k (n+1) a) =
    ∑ b, originalPointAffineDehom C E σ k
      (originalCommonPolynomialMatrix C E σ n b a) •
        originalPointAffineCommonBaseChangedBasis C E σ k n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointAffineScalar C E σ k).toAlgebra
  change (ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).map
    (s3bAffineSectionMap _ (originalCommonDifferential C E n))
      ((1 : originalPointAffineRing C) ⊗ₜ originalPointAffineCommonBasis C E σ k (n+1) a) = _
  rw [ModuleCat.ExtendScalars.map_tmul,originalPointAffineCommonBasis_apply]
  change (1 : originalPointAffineRing C) ⊗ₜ
    ((originalCommonDifferential C E n).app _
      (originalPointTwistFrame C E σ k _ _ a)) = _
  rw [originalPointTwist_frame,TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [originalPointAffineCommonBaseChangedBasis,Module.Basis.baseChange_apply,
    originalPointAffineCommonBasis_apply,originalCommonPolynomialMatrix,
    originalPointTwistPolynomial_dehom]
  rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul']
  simp

/-- The actual homogeneous H, now a map on the original extended modules. -/
private def originalPointAffineH (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineCommonResolution C E σ k).complex.X n ⟶
      (originalPointAffineTargetResolution C E σ k).complex.X (n+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom ((originalPointAffineCommonBaseChangedBasis C E σ k n).constr
    (originalPointAffineRing C) (originalPointAffineHColumn C E σ k n))

private theorem originalPointAffineH_basis (k : J) (n : ℕ)
    (a : Fin (originalCommonRank C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineH C E σ k n
      (originalPointAffineCommonBaseChangedBasis C E σ k n a) =
      originalPointAffineHColumn C E σ k n a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointAffineCommonBaseChangedBasis C E σ k n).constr_basis _ _ a

private theorem originalPointAffineH_zero (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineH C E σ k 0 ≫
      (originalPointAffineTargetResolution C E σ k).complex.d 1 0 =
    (originalPointAffineRight C E σ k).f 0 ≫
      (originalPointAffineKappaHom C E σ k).hom.f 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply (originalPointAffineCommonBaseChangedBasis C E σ k 0).ext
  intro a
  have hh := congrArg
    (originalPointTermMap (originalPointAffineDehom C E σ k) C.dimension 0)
    (originalPointCartierH_zero C E σ k a)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,originalPointAffineH_basis,
    originalPointAffineRight_basis,map_sum,map_smul,originalPointAffineKappaTerm_basis]
  simpa only [originalPointAffineHColumn,originalPointAffineKappaColumn,
    originalPointTermMap_differential,originalPointAffineEquations,
    originalPointCartierComposite,map_sum,originalPointTermMap_smul] using hh

/-- This is the literal all-column nullhomotopy equation in the actual
module complexes; the shifted negative Q block is not suppressed. -/
private theorem originalPointAffineH_succ (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineH C E σ k (n+1) ≫
      (originalPointAffineTargetResolution C E σ k).complex.d (n+2) (n+1) =
    (originalPointAffineRight C E σ k).f (n+1) ≫
      (originalPointAffineKappaHom C E σ k).hom.f (n+1) -
    (originalPointAffineCommonResolution C E σ k).complex.d (n+1) n ≫
      originalPointAffineH C E σ k n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply (originalPointAffineCommonBaseChangedBasis C E σ k (n+1)).ext
  intro a
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sub,
    LinearMap.sub_apply,originalPointAffineH_basis,originalPointAffineRight_basis,
    originalPointAffineCommonDifferential_basis,map_sum,map_smul,
    originalPointAffineKappaTerm_basis]
  exact originalPointAffineHColumn_succ C E σ k n a

private def originalPointAffineIdealInclusion (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).map
    (s3bAffineSectionMap
      (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)) ιI)

private def originalPointAffineRightHom (k : J) :
    ProjectiveResolution.Hom (originalPointAffineCommonResolution C E σ k)
      (originalPointAffineSourceResolution C E σ k)
      (originalPointAffineIdealInclusion C E σ k) where
  hom := originalPointAffineRight C E σ k
  hom_f_zero_comp_π_f_zero := by
    have h := (commonTwistSectionRightHom (𝓞 K) C.dimension GI GX ιI
      (standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k))
      (standardOpen_isAffine (𝓞 K) C.dimension (originalPointChart C E σ k))
      (originalPointChart C E σ k) le_rfl).hom_f_zero_comp_π_f_zero
    have hh := congrArg (ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).map h
    simpa only [Functor.map_comp,originalPointAffineRight,
      originalPointAffineIdealInclusion,Functor.mapProjectiveResolution,
      Functor.mapHomologicalComplex_obj_X,Functor.mapHomologicalComplex_map_f,
      ChainComplex.single₀_map_f_zero,Category.comp_id,Category.id_comp] using hh

/-- The affine cone resolves the original WHOLE Cartier quotient on this
chart. It is not called a resolution of one point before localization. -/
private def originalPointAffineCartierQuotient (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.of (originalPointAffineRing C)
    (_ ⧸ LinearMap.range (originalPointAffineIdealInclusion C E σ k).hom)

private def originalPointAffineConeTerm (k : J) : ℕ → ModuleCat (originalPointAffineRing C)
  | 0 => (originalPointAffineSourceResolution C E σ k).complex.X 0
  | n+1 => ModuleCat.of (originalPointAffineRing C)
      ((originalPointAffineSourceResolution C E σ k).complex.X (n+1) ×
       (originalPointAffineCommonResolution C E σ k).complex.X n)

/-- Literal primal cone convention: old P first, shifted Q second,
d(x,y)=(dP x+r y,-dQ y). -/
private def originalPointAffineConeDifferential (k : J) :
    (n : ℕ) → originalPointAffineConeTerm C E σ k (n+1) ⟶
      originalPointAffineConeTerm C E σ k n
  | 0 => ModuleCat.ofHom
      (((originalPointAffineSourceResolution C E σ k).complex.d 1 0).hom.comp
        (LinearMap.fst _ _ _) +
       ((originalPointAffineRight C E σ k).f 0).hom.comp (LinearMap.snd _ _ _))
  | n+1 => ModuleCat.ofHom
      ((((originalPointAffineSourceResolution C E σ k).complex.d (n+2) (n+1)).hom.comp
          (LinearMap.fst _ _ _) +
        ((originalPointAffineRight C E σ k).f (n+1)).hom.comp (LinearMap.snd _ _ _)).prod
       (-((originalPointAffineCommonResolution C E σ k).complex.d (n+1) n).hom.comp
          (LinearMap.snd _ _ _)))

private theorem originalPointAffineConeDifferential_squared (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineConeDifferential C E σ k (n+1) ≫
      originalPointAffineConeDifferential C E σ k n = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hc := congrArg (fun f => f x.2)
    ((originalPointAffineRight C E σ k).comm (n+1) n)
  have hp := congrArg (fun f => f x.1)
    ((originalPointAffineSourceResolution C E σ k).complex.d_comp_d (n+2) (n+1) n)
  cases n with
  | zero =>
    simpa only [originalPointAffineConeDifferential,ModuleCat.hom_comp,
      LinearMap.comp_apply,LinearMap.add_apply,LinearMap.prod_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,LinearMap.neg_apply,
      map_add,map_neg,ModuleCat.hom_zero,LinearMap.zero_apply,hp,zero_add,
      ← hc,add_neg_cancel] using (rfl : (0 : (originalPointAffineSourceResolution C E σ k).complex.X 0) = 0)
  | succ n =>
    have hq := congrArg (fun f => f x.2)
      ((originalPointAffineCommonResolution C E σ k).complex.d_comp_d (n+2) (n+1) n)
    apply Prod.ext
    · simpa only [originalPointAffineConeDifferential,ModuleCat.hom_comp,
        LinearMap.comp_apply,LinearMap.add_apply,LinearMap.prod_apply,
        LinearMap.fst_apply,LinearMap.snd_apply,LinearMap.neg_apply,
        map_add,map_neg,ModuleCat.hom_zero,LinearMap.zero_apply,hp,zero_add,
        ← hc,add_neg_cancel]
    · simpa only [originalPointAffineConeDifferential,ModuleCat.hom_comp,
        LinearMap.comp_apply,LinearMap.prod_apply,LinearMap.snd_apply,
        LinearMap.neg_apply,map_neg,neg_neg,ModuleCat.hom_zero,
        LinearMap.zero_apply] using hq

private def originalPointAffineConeComplex (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ChainComplex (ModuleCat (originalPointAffineRing C)) ℕ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ChainComplex.of (originalPointAffineConeTerm C E σ k)
    (originalPointAffineConeDifferential C E σ k)
    (originalPointAffineConeDifferential_squared C E σ k)

/-- κ and H are used together on this literal cone. -/
private def originalPointAffineConeKappaTerm (k : J) :
    (n : ℕ) → (originalPointAffineConeComplex C E σ k).X n ⟶
      (originalPointAffineTargetResolution C E σ k).complex.X n
  | 0 => (originalPointAffineKappaHom C E σ k).hom.f 0
  | n+1 => ModuleCat.ofHom
      (((originalPointAffineKappaHom C E σ k).hom.f (n+1)).hom.comp
        (LinearMap.fst _ _ _) +
       (originalPointAffineH C E σ k n).hom.comp (LinearMap.snd _ _ _))

private theorem originalPointAffineConeKappaTerm_chain (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineConeKappaTerm C E σ k (n+1) ≫
      (originalPointAffineTargetResolution C E σ k).complex.d (n+1) n =
    (originalPointAffineConeComplex C E σ k).d (n+1) n ≫
      originalPointAffineConeKappaTerm C E σ k n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hk := congrArg (fun f => f x.1)
    ((originalPointAffineKappaHom C E σ k).hom.comm (n+1) n)
  cases n with
  | zero =>
    have hh := congrArg (fun f => f x.2) (originalPointAffineH_zero C E σ k)
    simpa only [originalPointAffineConeComplex,ChainComplex.of_d,
      originalPointAffineConeKappaTerm,originalPointAffineConeDifferential,
      ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,map_add] using congrArg₂ (·+·) hk hh
  | succ n =>
    have hh := congrArg (fun f => f x.2) (originalPointAffineH_succ C E σ k n)
    simp only [originalPointAffineConeComplex,ChainComplex.of_d,
      originalPointAffineConeKappaTerm,originalPointAffineConeDifferential,
      ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.prod_apply,LinearMap.fst_apply,LinearMap.snd_apply,
      LinearMap.neg_apply,map_add,map_neg]
    rw [hk,hh]
    simp only [sub_eq_add_neg,add_assoc]

/-- SAME strict comparison on every degree, including its genuine lower
negative block. Exactness and the one-point stalk quotient are separate. -/
private def originalPointAffineConeKappa (k : J) :
    originalPointAffineConeComplex C E σ k ⟶
      (originalPointAffineTargetResolution C E σ k).complex where
  f := originalPointAffineConeKappaTerm C E σ k
  comm' i j hij := by
    by_cases h : i = j+1
    · subst i
      exact originalPointAffineConeKappaTerm_chain C E σ k j
    · rw [(originalPointAffineConeComplex C E σ k).shape i j
        (by simpa [ComplexShape.down_Rel] using h),
        (originalPointAffineTargetResolution C E σ k).complex.shape i j
        (by simpa [ComplexShape.down_Rel] using h)]
      simp

private theorem originalPointAffineIdealInclusion_injective (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Function.Injective (originalPointAffineIdealInclusion C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let V := standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)
  letI : Mono ιI := inferInstance
  letI : Mono (s3bAffineSectionMap V ιI) := by
    change Mono ((SheafOfModules.evaluation _ (Opposite.op V)).map ιI)
    infer_instance
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (originalPointAffineScalar_flat C E σ k)
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

private def originalPointAffineCartierProjection (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    _ ⟶ originalPointAffineCartierQuotient C E σ k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom (LinearMap.range (originalPointAffineIdealInclusion C E σ k).hom).mkQ

private def originalPointAffineConeAugmentationZero (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineConeComplex C E σ k).X 0 ⟶
      originalPointAffineCartierQuotient C E σ k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointAffineSourceResolution C E σ k).π.f 0 ≫
    originalPointAffineCartierProjection C E σ k

private theorem originalPointAffineConeAugmentationZero_condition (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineConeComplex C E σ k).d 1 0 ≫
      originalPointAffineConeAugmentationZero C E σ k = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hp := congrArg (fun f => f x.1)
    (originalPointAffineSourceResolution C E σ k).complex_d_comp_π_f_zero
  have hr := congrArg (fun f => f x.2)
    (originalPointAffineRightHom C E σ k).hom_f_zero_comp_π_f_zero
  change (LinearMap.range (originalPointAffineIdealInclusion C E σ k).hom).mkQ
    ((originalPointAffineSourceResolution C E σ k).π.f 0
      ((originalPointAffineSourceResolution C E σ k).complex.d 1 0 x.1 +
        (originalPointAffineRight C E σ k).f 0 x.2)) = 0
  rw [map_add,hp,zero_add,hr]
  exact Submodule.Quotient.eq_zero_iff_mem.mpr ⟨_,rfl⟩

private def originalPointAffineConeAugmentation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineConeComplex C E σ k ⟶
      (ChainComplex.single₀ (ModuleCat (originalPointAffineRing C))).obj
        (originalPointAffineCartierQuotient C E σ k) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨originalPointAffineConeAugmentationZero C E σ k,
      originalPointAffineConeAugmentationZero_condition C E σ k⟩

/-- Direct exactness of the ORIGINAL cone. The only new argument is the
one Cartier row: injectivity of its original ideal inclusion. -/
private theorem originalPointAffineCone_exact_succ (k : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineConeComplex C E σ k).ExactAt (n+1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  cases n with
  | zero =>
    change (originalPointAffineSourceResolution C E σ k).complex.d 1 0 x.1 +
      (originalPointAffineRight C E σ k).f 0 x.2 = 0 at hx
    have hqy : (originalPointAffineCommonResolution C E σ k).π.f 0 x.2 = 0 := by
      apply originalPointAffineIdealInclusion_injective C E σ k
      have h := congrArg ((originalPointAffineSourceResolution C E σ k).π.f 0) hx
      have hp := congrArg (fun f => f x.1)
        (originalPointAffineSourceResolution C E σ k).complex_d_comp_π_f_zero
      have hr := congrArg (fun f => f x.2)
        (originalPointAffineRightHom C E σ k).hom_f_zero_comp_π_f_zero
      simpa only [map_add,map_zero,hp,zero_add,hr] using h
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff.mp
      (originalPointAffineCommonResolution C E σ k).exact₀) x.2 hqy
    have hpx : (originalPointAffineSourceResolution C E σ k).complex.d 1 0
        (x.1 + (originalPointAffineRight C E σ k).f 1 z) = 0 := by
      have hr := congrArg (fun f => f z) ((originalPointAffineRight C E σ k).comm 1 0)
      simpa only [map_add,hr,hz] using hx
    obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff.mp
      ((originalPointAffineSourceResolution C E σ k).exact_succ 0)) _ hpx
    refine ⟨(v,-z),?_⟩
    apply Prod.ext
    · change (originalPointAffineSourceResolution C E σ k).complex.d 2 1 v +
        (originalPointAffineRight C E σ k).f 1 (-z) = x.1
      rw [hv,map_neg,add_neg_cancel_right]
    · change -(originalPointAffineCommonResolution C E σ k).complex.d 1 0 (-z) = x.2
      rw [map_neg,neg_neg,hz]
  | succ n =>
    have hxP := congrArg Prod.fst hx
    have hxQ := congrArg Prod.snd hx
    change (originalPointAffineSourceResolution C E σ k).complex.d (n+2) (n+1) x.1 +
      (originalPointAffineRight C E σ k).f (n+1) x.2 = 0 at hxP
    change -(originalPointAffineCommonResolution C E σ k).complex.d (n+1) n x.2 = 0 at hxQ
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff.mp
      ((originalPointAffineCommonResolution C E σ k).exact_succ n)) x.2
        (neg_eq_zero.mp hxQ)
    have hpx : (originalPointAffineSourceResolution C E σ k).complex.d (n+2) (n+1)
        (x.1 + (originalPointAffineRight C E σ k).f (n+2) z) = 0 := by
      have hr := congrArg (fun f => f z)
        ((originalPointAffineRight C E σ k).comm (n+2) (n+1))
      simpa only [map_add,hr,hz] using hxP
    obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff.mp
      ((originalPointAffineSourceResolution C E σ k).exact_succ (n+1))) _ hpx
    refine ⟨(v,-z),?_⟩
    apply Prod.ext
    · change (originalPointAffineSourceResolution C E σ k).complex.d (n+3) (n+2) v +
        (originalPointAffineRight C E σ k).f (n+2) (-z) = x.1
      rw [hv,map_neg,add_neg_cancel_right]
    · change -(originalPointAffineCommonResolution C E σ k).complex.d (n+2) (n+1) (-z) = x.2
      rw [map_neg,neg_neg,hz]

private theorem originalPointAffineCone_exact_augmentation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ShortComplex.mk ((originalPointAffineConeComplex C E σ k).d 1 0)
      (originalPointAffineConeAugmentationZero C E σ k)
      (originalPointAffineConeAugmentationZero_condition C E σ k)).Exact := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨a,ha⟩ := Submodule.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((originalPointAffineCommonResolution C E σ k).π.f 0)) a
  have hpx : (originalPointAffineSourceResolution C E σ k).π.f 0
      (x - (originalPointAffineRight C E σ k).f 0 y) = 0 := by
    have hr := congrArg (fun f => f y)
      (originalPointAffineRightHom C E σ k).hom_f_zero_comp_π_f_zero
    rw [map_sub,hr,hy,ha,sub_self]
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff.mp
    (originalPointAffineSourceResolution C E σ k).exact₀) _ hpx
  refine ⟨(v,y),?_⟩
  change (originalPointAffineSourceResolution C E σ k).complex.d 1 0 v +
    (originalPointAffineRight C E σ k).f 0 y = x
  rw [hv,sub_add_cancel]

private theorem originalPointAffineConeAugmentationZero_surjective (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Function.Surjective (originalPointAffineConeAugmentationZero C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Submodule.mkQ_surjective _).comp
    ((ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi ((originalPointAffineSourceResolution C E σ k).π.f 0)))

/-- Actual all-column original Cartier-cone projective resolution. Its
quotient is still the whole affine E, not falsely identified with one point. -/
private def originalPointAffineConeResolution (k : J) :
    ProjectiveResolution (originalPointAffineCartierQuotient C E σ k) where
  complex := originalPointAffineConeComplex C E σ k
  projective n := by
    cases n with
    | zero => exact (originalPointAffineSourceResolution C E σ k).projective 0
    | succ n =>
      change Projective (ModuleCat.of (originalPointAffineRing C)
        ((originalPointAffineSourceResolution C E σ k).complex.X (n+1) ×
          (originalPointAffineCommonResolution C E σ k).complex.X n))
      infer_instance
  π := originalPointAffineConeAugmentation C E σ k
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · exact ⟨originalPointAffineCone_exact_augmentation C E σ k,
          (ModuleCat.epi_iff_surjective _).mpr
            (originalPointAffineConeAugmentationZero_surjective C E σ k)⟩
      all_goals rfl
    | succ n =>
      rw [HomologicalComplex.quasiIsoAt_iff_exactAt']
      · exact originalPointAffineCone_exact_succ C E σ k n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- The actual point evaluation kills the original ideal. This follows from
the displayed H₀ equation and the original augmentations, not a new scalar
vanishing premise. -/
private theorem originalPointAffineAugmentation_ideal_zero (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineIdealInclusion C E σ k ≫
      originalPointAffineAugmentationMap C E σ k = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (cancel_epi ((originalPointAffineCommonResolution C E σ k).π.f 0)).mp
  rw [comp_zero]
  calc
    (originalPointAffineCommonResolution C E σ k).π.f 0 ≫
        originalPointAffineIdealInclusion C E σ k ≫
        originalPointAffineAugmentationMap C E σ k =
      (originalPointAffineRight C E σ k).f 0 ≫
        (originalPointAffineKappaHom C E σ k).hom.f 0 ≫
        (originalPointAffineTargetResolution C E σ k).π.f 0 := by
      rw [← Category.assoc,
        ← (originalPointAffineRightHom C E σ k).hom_f_zero_comp_π_f_zero,
        Category.assoc,
        ← (originalPointAffineKappaHom C E σ k).hom_f_zero_comp_π_f_zero]
    _ = originalPointAffineH C E σ k 0 ≫
        (originalPointAffineTargetResolution C E σ k).complex.d 1 0 ≫
        (originalPointAffineTargetResolution C E σ k).π.f 0 := by
      rw [← Category.assoc,← originalPointAffineH_zero,Category.assoc]
    _ = 0 := by
      rw [(originalPointAffineTargetResolution C E σ k).complex_d_comp_π_f_zero,comp_zero]

/-- Actual evaluation O_E→O_p on the whole affine Cartier quotient. Only
a subsequent stalk specialization may turn this map into an isomorphism. -/
private def originalPointAffineCartierToPoint (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineCartierQuotient C E σ k ⟶
      equationSyzygy (originalPointAffineEquations C E σ k) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom
    ((LinearMap.range (originalPointAffineIdealInclusion C E σ k).hom).liftQ
      (originalPointAffineAugmentationMap C E σ k).hom (by
        rintro x ⟨y,rfl⟩
        exact congrArg (fun f => f y) (originalPointAffineAugmentation_ideal_zero C E σ k)))

private theorem originalPointAffineCartierToPoint_projection (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineCartierProjection C E σ k ≫
      originalPointAffineCartierToPoint C E σ k =
    originalPointAffineAugmentationMap C E σ k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  exact Submodule.liftQ_mkQ _ _ _

/-- The actual κ/H cone map has exactly the Cartier-to-point augmentation.
No scalar or homotopy normalization is supplied to this Hom. -/
private def originalPointAffineConeKappaHom (k : J) :
    ProjectiveResolution.Hom (originalPointAffineConeResolution C E σ k)
      (originalPointAffineTargetResolution C E σ k)
      (originalPointAffineCartierToPoint C E σ k) where
  hom := originalPointAffineConeKappa C E σ k
  hom_f_zero_comp_π_f_zero := by
    change (originalPointAffineKappaHom C E σ k).hom.f 0 ≫
        (originalPointAffineTargetResolution C E σ k).π.f 0 =
      (originalPointAffineSourceResolution C E σ k).π.f 0 ≫
        originalPointAffineCartierProjection C E σ k ≫
        originalPointAffineCartierToPoint C E σ k
    rw [originalPointAffineCartierToPoint_projection]
    exact (originalPointAffineKappaHom C E σ k).hom_f_zero_comp_π_f_zero

/-- This exact comparison can now be replaced by the projective lift of the
SAME quotient map, with an actual augmentation-preserving homotopy. -/
private def originalPointAffineConeKappa_liftHomotopy (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Homotopy (originalPointAffineConeKappaHom C E σ k).hom
      (ProjectiveResolution.lift (originalPointAffineCartierToPoint C E σ k)
        (originalPointAffineConeResolution C E σ k)
        (originalPointAffineTargetResolution C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ProjectiveResolution.liftHomotopy (originalPointAffineCartierToPoint C E σ k)
    _ _ (originalPointAffineConeKappaHom C E σ k).hom_comp_π (by simp)

/-- Pullback of the actual top point cochain is precisely the TWO-summand
cone cochain. Its original Laurent singleton sign is retained in y. -/
private def originalPointAffineConeTopHom (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointAffineConeKappaHom C E σ k).hom.f C.dimension ≫
    ModuleCat.ofHom (originalPointAffineTopHom C E σ k)

private theorem originalPointAffineConeTopHom_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineConeResolution C E σ k).complex.d (C.dimension+1) C.dimension ≫
      originalPointAffineConeTopHom C E σ k = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointAffineConeTopHom,← Category.assoc,
    ← (originalPointAffineConeKappaHom C E σ k).hom.comm,Category.assoc]
  rw [equationChainProjectiveResolution_top_closed,comp_zero]

/-- Literal Mathlib Ext naturality on the ORIGINAL Cartier cone. This is
not yet the conormal identification of its quotient with the Green df/f. -/
private theorem originalPointAffineConeKappa_extMk (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CategoryTheory.Abelian.Ext.mk₀ (originalPointAffineCartierToPoint C E σ k)).comp
      ((originalPointAffineTargetResolution C E σ k).extMk
        (ModuleCat.ofHom (originalPointAffineTopHom C E σ k)) (C.dimension+1) rfl
        (equationChainProjectiveResolution_top_closed _ _ _)) (Nat.zero_add _) =
    (originalPointAffineConeResolution C E σ k).extMk
      (originalPointAffineConeTopHom C E σ k) (C.dimension+1) rfl
      (originalPointAffineConeTopHom_closed C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ProjectiveResolution.mk₀_comp_extMk
    (ModuleCat.ofHom (originalPointAffineTopHom C E σ k)) (C.dimension+1) rfl
    (equationChainProjectiveResolution_top_closed _ _ _)
    (originalPointAffineConeKappaHom C E σ k)

private abbrev originalPointAmbientStalk (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (complexProjectiveAmbient C₀ σ).presheaf.stalk
    (originalAmbientPoint C E σ k (IsLocalRing.closedPoint (CommRingCat.of ℂ)))

private theorem originalPointAmbient_mem_chart (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAmbientPoint C E σ k (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈
      complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← originalPointChartLift_comp]
  exact ((originalPointChartLift C E σ k).val
    (IsLocalRing.closedPoint (CommRingCat.of ℂ))).property

/-- Prescribed chart germ at the SAME original complex point. -/
private def originalPointStalkScalar (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointAffineRing C →+* originalPointAmbientStalk C E σ k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((complexProjectiveAmbient C₀ σ).presheaf.germ
      (complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k))
      (originalAmbientPoint C E σ k (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
      (originalPointAmbient_mem_chart C E σ k)).hom.comp
    (complexProjectiveAmbientPolynomialAlgEquiv C₀ σ (originalPointChart C E σ k)).toRingEquiv.toRingHom

/-- This specialization is flat because it is the actual affine chart
localization, preceded by the original polynomial coordinate isomorphism. -/
private theorem originalPointStalkScalar_flat (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkScalar C E σ k).Flat := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let U := complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k)
  let hU := complexProjectiveAmbientChart_isAffine C₀ σ (originalPointChart C E σ k)
  let x : U := ⟨_, originalPointAmbient_mem_chart C E σ k⟩
  letI := (complexProjectiveAmbient C₀ σ).presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  have hg : (((complexProjectiveAmbient C₀ σ).presheaf.germ U x x.property).hom).Flat := by
    change (algebraMap Γ(complexProjectiveAmbient C₀ σ,U)
      (originalPointAmbientStalk C E σ k)).Flat
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (originalPointAmbientStalk C E σ k)
        (hU.primeIdealOf x).asIdeal.primeCompl)
  exact (RingHom.Flat.of_bijective
    (complexProjectiveAmbientPolynomialAlgEquiv C₀ σ (originalPointChart C E σ k)).bijective).comp hg

/-- Localize the original affine cone, without changing its terms,
augmentation, κ, H or original arithmetic scalar extension. -/
private def originalPointStalkConeResolution (k : J) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let F := ModuleCat.extendScalars (originalPointStalkScalar C E σ k)
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (originalPointStalkScalar_flat C E σ k)
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (originalPointStalkScalar C E σ k))
  exact F.mapProjectiveResolution (originalPointAffineConeResolution C E σ k)

private def originalPointStalkPointResolution (k : J) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let F := ModuleCat.extendScalars (originalPointStalkScalar C E σ k)
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (originalPointStalkScalar_flat C E σ k)
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (originalPointStalkScalar C E σ k))
  exact F.mapProjectiveResolution (originalPointAffineTargetResolution C E σ k)

private def originalPointStalkCartierToPoint (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
    (originalPointAffineCartierToPoint C E σ k)

/-- The actual original cone comparison survives localization over the
localization of its original quotient map, not an unspecified equivalence. -/
private def originalPointStalkConeKappaHom (k : J) :
    ProjectiveResolution.Hom (originalPointStalkConeResolution C E σ k)
      (originalPointStalkPointResolution C E σ k)
      (originalPointStalkCartierToPoint C E σ k) where
  hom := ((ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).mapHomologicalComplex
    (ComplexShape.down ℕ)).map (originalPointAffineConeKappaHom C E σ k).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
      (originalPointAffineConeKappaHom C E σ k).hom_f_zero_comp_π_f_zero
    simpa only [Functor.map_comp,originalPointStalkCartierToPoint,
      Functor.mapProjectiveResolution,Functor.mapHomologicalComplex_obj_X,
      Functor.mapHomologicalComplex_map_f,ChainComplex.single₀_map_f_zero,
      Category.comp_id,Category.id_comp] using h

private def originalPointStalkConeKappa_liftHomotopy (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Homotopy (originalPointStalkConeKappaHom C E σ k).hom
      (ProjectiveResolution.lift (originalPointStalkCartierToPoint C E σ k)
        (originalPointStalkConeResolution C E σ k)
        (originalPointStalkPointResolution C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ProjectiveResolution.liftHomotopy (originalPointStalkCartierToPoint C E σ k)
    _ _ (originalPointStalkConeKappaHom C E σ k).hom_comp_π (by simp)

/-- The ideal of the original linear equations after this literal germ map.
Its identification with the appended frozen-parameter ideal is NOT assumed. -/
private def originalPointStalkLinearIdeal (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Ideal (originalPointAmbientStalk C E σ k) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointAffineIdeal C E σ k).map (originalPointStalkScalar C E σ k)

/-- Native quotient model of the localized point augmentation, with its
canonical tensor-quotient map, not a chosen vector-space isomorphism. -/
private def originalPointStalkPointQuotientIso (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).obj
      (equationSyzygy (originalPointAffineEquations C E σ k) 0) ≅
    ModuleCat.of (originalPointAmbientStalk C E σ k)
      ((originalPointAmbientStalk C E σ k) ⧸ originalPointStalkLinearIdeal C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointStalkScalar C E σ k).toAlgebra
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot
    (originalPointAmbientStalk C E σ k) (originalPointAffineIdeal C E σ k)).symm.toLinearEquiv.toModuleIso

/-- Exact accepted chart ideal application on the SAME q and index chosen
by the original unit augmentation, without re-choosing a chart. -/
private theorem originalPointAffineIdeal_actual_chart (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointAffineIdeal C E σ k).map
      (complexProjectiveAmbientPolynomialAlgEquiv C₀ σ
        (originalPointChart C E σ k)).toRingEquiv.toRingHom =
    RingHom.ker ((originalAmbientPoint C E σ k).app
      (complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k))).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointAffineIdeal,Ideal.map_span,← Set.range_comp]
  simpa only [Function.comp_def,originalPointAffineEquations_apply,
    originalPointCoordinates] using
    (actualPointChartIdeal C₀ σ (originalPointChart C E σ k)
      (originalAmbientPoint C E σ k) (originalPointChartLift C E σ k)
      (originalPointChartLift_comp C E σ k)).1

private theorem originalPointAmbientStalk_point_kernel (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RingHom.ker (Scheme.stalkClosedPointTo (originalAmbientPoint C E σ k)).hom =
      IsLocalRing.maximalIdeal (originalPointAmbientStalk C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext z
  rw [RingHom.mem_ker,IsLocalRing.mem_maximalIdeal,
    ← isUnit_map_iff (Scheme.stalkClosedPointTo (originalAmbientPoint C E σ k)).hom z]
  simp only [isUnit_iff_ne_zero,not_not]

/-- The original rational-point chart kernel is the localization prime.
No local complete-intersection presentation is used in this equality. -/
private theorem originalPointAmbient_chartPrime (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((complexProjectiveAmbientChart_isAffine C₀ σ (originalPointChart C E σ k)).primeIdealOf
      ⟨_,originalPointAmbient_mem_chart C E σ k⟩).asIdeal =
    RingHom.ker ((originalAmbientPoint C E σ k).app
      (complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k))).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let U := complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k)
  let hU := complexProjectiveAmbientChart_isAffine C₀ σ (originalPointChart C E σ k)
  let x : U := ⟨_,originalPointAmbient_mem_chart C E σ k⟩
  letI := (complexProjectiveAmbient C₀ σ).presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  rw [← IsLocalization.AtPrime.comap_maximalIdeal
    (originalPointAmbientStalk C E σ k) (hU.primeIdealOf x).asIdeal,
    ← originalPointAmbientStalk_point_kernel C E σ k,RingHom.comap_ker]
  have hh := Scheme.germ_stalkClosedPointTo (originalAmbientPoint C E σ k) U
    (originalPointAmbient_mem_chart C E σ k)
  let e := (Spec (CommRingCat.of ℂ)).presheaf.mapIso
      (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem
        (originalAmbientPoint C E σ k) (originalPointAmbient_mem_chart C E σ k)).symm).op ≪≫
    Scheme.ΓSpecIso (CommRingCat.of ℂ)
  change RingHom.ker
    (((complexProjectiveAmbient C₀ σ).presheaf.germ U x x.property ≫
      Scheme.stalkClosedPointTo (originalAmbientPoint C E σ k)).hom) = _
  rw [hh]
  exact RingHom.ker_comp_of_injective ((originalAmbientPoint C E σ k).app U).hom
    e.commRingCatIsoToRingEquiv.injective

/-- The localized homogeneous point equations cut out precisely the SAME
ambient point maximal ideal. This is not a point generator at curve codimension. -/
private theorem originalPointStalkLinearIdeal_maximal (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointStalkLinearIdeal C E σ k =
      IsLocalRing.maximalIdeal (originalPointAmbientStalk C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let U := complexProjectiveAmbientChartOpen C₀ σ (originalPointChart C E σ k)
  let hU := complexProjectiveAmbientChart_isAffine C₀ σ (originalPointChart C E σ k)
  let x : U := ⟨_,originalPointAmbient_mem_chart C E σ k⟩
  letI := (complexProjectiveAmbient C₀ σ).presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  rw [originalPointStalkLinearIdeal,originalPointStalkScalar,← Ideal.map_map,
    originalPointAffineIdeal_actual_chart,← originalPointAmbient_chartPrime]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf x).asIdeal _

/-- The original point family, localized at the SAME actual point. -/
private def originalPointStalkLinearEquations (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin C.dimension → originalPointAmbientStalk C E σ k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  fun r => originalPointStalkScalar C E σ k
    (originalPointAffineEquations C E σ k r)

/-- Convert just the retained actual affine family to the list receiver of
Mathlib's existing flat base-change theorem. No new equation is selected. -/
private theorem originalPointAffineEquations_weaklyRegular (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RingTheory.Sequence.IsWeaklyRegular (originalPointAffineRing C)
      (List.ofFn (originalPointAffineEquations C E σ k)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have aux (n : ℕ) (g : Fin n → originalPointAffineRing C)
      (hg : RegularEquationFamily n g) :
      RingTheory.Sequence.IsWeaklyRegular (originalPointAffineRing C) (List.ofFn g) := by
    induction n with
    | zero => simpa using RingTheory.Sequence.IsWeaklyRegular.nil
        (originalPointAffineRing C) (originalPointAffineRing C)
    | succ n ih =>
      rw [List.ofFn_succ',List.concat_eq_append,
        RingTheory.Sequence.isWeaklyRegular_append_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      refine ⟨ih (fun a => g a.castSucc) hg.1, ?_⟩
      rw [ideal_smul_top_self,ofList_ofFn_ideal]
      exact (quotient_regular_iff _ _).mpr hg.2
  exact aux C.dimension (originalPointAffineEquations C E σ k)
    (originalPointAffineEquations_regular C E σ k)

/-- Actual localization preserves the original regular point equations. -/
private theorem originalPointStalkLinearEquations_regular (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RegularEquationFamily C.dimension (originalPointStalkLinearEquations C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointStalkScalar C E σ k).toAlgebra
  letI : Module.Flat (originalPointAffineRing C) (originalPointAmbientStalk C E σ k) :=
    RingHom.flat_algebraMap_iff.mp (originalPointStalkScalar_flat C E σ k)
  apply regularEquationFamily_of_isWeaklyRegular
  have h := (originalPointAffineEquations_weaklyRegular C E σ k).of_flat
    (S := originalPointAmbientStalk C E σ k)
  simpa only [originalPointStalkLinearEquations,List.ofFn_comp',
    RingHom.algebraMap_toAlgebra] using h

/-- Its ideal is the SAME original ambient point maximal ideal. -/
private theorem originalPointStalkLinearEquations_ideal (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    familyIdeal (originalPointStalkLinearEquations C E σ k) =
      IsLocalRing.maximalIdeal (originalPointAmbientStalk C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [familyIdeal,originalPointStalkLinearEquations,Set.range_comp,
    ← Ideal.map_span]
  exact originalPointStalkLinearIdeal_maximal C E σ k

/- SOURCE ONLY / UNCOMPILED. APPEND inside Data32's existing namespace before
its final end, after originalPointStalkLinearEquations_ideal. Add import
FaltingsRREquationResolutionScalarExtension. All private original variables,
points, equations and coefficient maps below are Data32's existing ones. -/

/-- The retained recursive resolution on precisely the mapped original
point equations. No independently chosen stalk resolution is used. -/
private def originalPointStalkEquationResolution (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationChainProjectiveResolution (originalPointStalkLinearEquations C E σ k)
    (originalPointStalkLinearEquations_regular C E σ k)

/-- The canonical tensor/quotient map for the same actual point family. -/
private def originalPointStalkEquationQuotientIso (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).obj
      (equationSyzygy (originalPointAffineEquations C E σ k) 0) ≅
    equationSyzygy (originalPointStalkLinearEquations C E σ k) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationQuotientScalarIso (originalPointStalkScalar C E σ k)
    (originalPointAffineEquations C E σ k)

/-- The literal tensor-of-pairs isomorphism, on every degree and the zero
term tail. It preserves the original Pn⊕Q(n−1) order and the minus-Q sign. -/
private def originalPointStalkEquationComplexIso (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkPointResolution C E σ k).complex ≅
      (originalPointStalkEquationResolution C E σ k).complex :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationChainScalarIso (originalPointStalkScalar C E σ k)
    (originalPointAffineEquations C E σ k)

/-- The same isomorphism with its actual augmentation square. -/
private def originalPointStalkEquationComparison (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ProjectiveResolution.Hom (originalPointStalkPointResolution C E σ k)
      (originalPointStalkEquationResolution C E σ k)
      (originalPointStalkEquationQuotientIso C E σ k).hom :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationResolutionScalarHom (originalPointStalkScalar C E σ k)
    (originalPointStalkScalar_flat C E σ k)
    (originalPointAffineEquations C E σ k)
    (originalPointAffineEquations_regular C E σ k)
    (originalPointStalkLinearEquations_regular C E σ k)

private theorem originalPointStalkEquationComparison_augmentation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkEquationComparison C E σ k).hom.f 0 ≫
      (originalPointStalkEquationResolution C E σ k).π.f 0 =
    (originalPointStalkPointResolution C E σ k).π.f 0 ≫
      (originalPointStalkEquationQuotientIso C E σ k).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simpa only [ChainComplex.single₀_map_f_zero] using
    (originalPointStalkEquationComparison C E σ k).hom_f_zero_comp_π_f_zero

/-- Literal top-generator normalization: no unit or sign is introduced by
localizing the existing equation resolution. -/
private theorem originalPointStalkEquationComparison_topGenerator (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkEquationComparison C E σ k).hom.f C.dimension
      ((1 : originalPointAmbientStalk C E σ k) ⊗ₜ[originalPointAffineRing C,
        originalPointStalkScalar C E σ k]
        equationTopGenerator (originalPointAffineRing C) C.dimension) =
      equationTopGenerator (originalPointAmbientStalk C E σ k) C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationTermScalarEquiv_topGenerator (originalPointStalkScalar C E σ k) C.dimension

/-- The exact original Laurent sign, now in the same ambient stalk. -/
private def originalPointStalkTopHom (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationHomTerm (originalPointAmbientStalk C E σ k) C.dimension C.dimension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((-1 : originalPointAmbientStalk C E σ k) ^ originalPointLaurentTopExponent C E σ k) •
    (equationTopHomEquiv (originalPointAmbientStalk C E σ k) C.dimension).symm 1

/-- Scalar extension on the target ring is the canonical tensor right
unitor. This is the actual localization of the original top cochain. -/
private def originalPointStalkScalarUnitIso (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).obj
      (ModuleCat.of (originalPointAffineRing C) (originalPointAffineRing C)) ≅
    ModuleCat.of (originalPointAmbientStalk C E σ k) (originalPointAmbientStalk C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointStalkScalar C E σ k).toAlgebra
  exact (AlgebraTensorModule.rid (originalPointAffineRing C)
    (originalPointAmbientStalk C E σ k) (originalPointAmbientStalk C E σ k)).toModuleIso

/-- Full original top-functional readback. BOTH the old Laurent coefficient
and the recursive equation orientation are retained. -/
private theorem originalPointStalkEquationComparison_topHom (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkEquationComparison C E σ k).hom.f C.dimension ≫
      ModuleCat.ofHom (originalPointStalkTopHom C E σ k) =
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
      (ModuleCat.ofHom (originalPointAffineTopHom C E σ k)) ≫
      (originalPointStalkScalarUnitIso C E σ k).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (originalPointStalkScalar C E σ k).toAlgebra
  simpa only [originalPointStalkEquationComparison,equationResolutionScalarHom,
    originalPointStalkTopHom,originalPointAffineTopHom,originalPointStalkScalarUnitIso,
    map_pow,map_neg,map_one] using
    equationChainScalarIso_topHom (originalPointStalkScalar C E σ k)
      (originalPointAffineEquations C E σ k)
      ((-1 : originalPointAffineRing C) ^ originalPointLaurentTopExponent C E σ k)

/-- The exact existing extMk naturality call for the displayed augmentation
and cochain. The preceding theorem identifies its RHS with the localization
of the original affine Laurent top functional, not a newly selected class. -/
private theorem originalPointStalkEquationComparison_extMk (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CategoryTheory.Abelian.Ext.mk₀
      (originalPointStalkEquationQuotientIso C E σ k).hom).comp
      ((originalPointStalkEquationResolution C E σ k).extMk
        (ModuleCat.ofHom (originalPointStalkTopHom C E σ k)) (C.dimension+1) rfl
        (equationChainProjectiveResolution_top_closed _ _ _)) (Nat.zero_add _) =
    (originalPointStalkPointResolution C E σ k).extMk
      ((originalPointStalkEquationComparison C E σ k).hom.f C.dimension ≫
        ModuleCat.ofHom (originalPointStalkTopHom C E σ k)) (C.dimension+1) rfl
      (by simp [← (originalPointStalkEquationComparison C E σ k).hom.comm_assoc,
        equationChainProjectiveResolution_top_closed]) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ProjectiveResolution.mk₀_comp_extMk
    (ModuleCat.ofHom (originalPointStalkTopHom C E σ k)) (C.dimension+1) rfl
    (equationChainProjectiveResolution_top_closed _ _ _)
    (originalPointStalkEquationComparison C E σ k)

/-- The SAME κ/H comparison followed by the canonical tensor-of-equations
map. Its augmentation is the original Cartier quotient-to-point map. -/
private def originalPointStalkConeEquationHom (k : J) :
    ProjectiveResolution.Hom (originalPointStalkConeResolution C E σ k)
      (originalPointStalkEquationResolution C E σ k)
      (originalPointStalkCartierToPoint C E σ k ≫
        (originalPointStalkEquationQuotientIso C E σ k).hom) where
  hom := (originalPointStalkConeKappaHom C E σ k).hom ≫
    (originalPointStalkEquationComparison C E σ k).hom
  hom_f_zero_comp_π_f_zero := by
    simp only [HomologicalComplex.comp_f,Category.assoc]
    rw [(originalPointStalkEquationComparison C E σ k).hom_f_zero_comp_π_f_zero]
    rw [← Category.assoc,
      (originalPointStalkConeKappaHom C E σ k).hom_f_zero_comp_π_f_zero]
    simp only [Category.assoc]

private def originalPointStalkConeTopHom (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkConeResolution C E σ k).complex.X C.dimension ⟶
      ModuleCat.of (originalPointAmbientStalk C E σ k) (originalPointAmbientStalk C E σ k) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointStalkConeEquationHom C E σ k).hom.f C.dimension ≫
    ModuleCat.ofHom (originalPointStalkTopHom C E σ k)

private theorem originalPointStalkConeTopHom_closed (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkConeResolution C E σ k).complex.d (C.dimension+1) C.dimension ≫
      originalPointStalkConeTopHom C E σ k = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointStalkConeTopHom,← Category.assoc,
    ← (originalPointStalkConeEquationHom C E σ k).hom.comm,Category.assoc]
  rw [equationChainProjectiveResolution_top_closed,comp_zero]

/-- The original point coefficient and the Mathlib extMk orientation are
both still present. No normalization is inferred from nonvanishing. -/
private theorem originalPointStalkTopHom_extMk (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkEquationResolution C E σ k).extMk
      (ModuleCat.ofHom (originalPointStalkTopHom C E σ k)) (C.dimension+1) rfl
      (equationChainProjectiveResolution_top_closed _ _ _) =
    ((Nat.choose (C.dimension+1) 2 : ℕ) : ℤ).negOnePow •
      (((-1 : originalPointAmbientStalk C E σ k)^originalPointLaurentTopExponent C E σ k) •
        equationExtTopGenerator (originalPointStalkLinearEquations C E σ k)
          (originalPointStalkLinearEquations_regular C E σ k)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hN : 0 < C.dimension := by rw [← C.codimension_add_one]; omega
  have aux {n : ℕ} (g : Fin n → originalPointAmbientStalk C E σ k)
      (hg : RegularEquationFamily n g) (hn : 0 < n)
      (a : originalPointAmbientStalk C E σ k) :
      (equationChainProjectiveResolution g hg).extMk
        (ModuleCat.ofHom (a • (equationTopHomEquiv _ n).symm 1)) (n+1) rfl
        (equationChainProjectiveResolution_top_closed _ _ _) =
      ((Nat.choose (n+1) 2 : ℕ) : ℤ).negOnePow • (a • equationExtTopGenerator g hg) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [equationChainProjectiveResolution_top_extMk_map,map_smul]
      rfl
  exact aux _ _ hN _

/-- Original point quotient expressed by its actual maximal ideal. -/
private def originalPointStalkMaximalQuotientIso (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationSyzygy (originalPointStalkLinearEquations C E σ k) 0 ≅
      ModuleCat.of (originalPointAmbientStalk C E σ k)
        ((originalPointAmbientStalk C E σ k) ⧸
          IsLocalRing.maximalIdeal (originalPointAmbientStalk C E σ k)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  equationQuotientIdealIso (originalPointStalkLinearEquations C E σ k) _
    (originalPointStalkLinearEquations_ideal C E σ k)

/-- This augmentation is fixed before any Ext class or trace is evaluated. -/
private def originalPointStalkCartierPointAugmentation (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointStalkCartierToPoint C E σ k ≫
    (originalPointStalkEquationQuotientIso C E σ k).hom ≫
    (originalPointStalkMaximalQuotientIso C E σ k).hom

/-- The actual local point class pulled back to the ORIGINAL Cartier quotient. -/
private def originalPointStalkCartierPointClass (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (CategoryTheory.Abelian.Ext.mk₀ (originalPointStalkCartierPointAugmentation C E σ k)).comp
    (equationExtGeneratorAtIdeal (originalPointStalkLinearEquations C E σ k)
      (originalPointStalkLinearEquations_regular C E σ k) _
      (originalPointStalkLinearEquations_ideal C E σ k)) (Nat.zero_add _)

private theorem originalPointStalkCartierPointClass_readback (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointStalkCartierPointClass C E σ k =
      (CategoryTheory.Abelian.Ext.mk₀
        (originalPointStalkCartierToPoint C E σ k ≫
          (originalPointStalkEquationQuotientIso C E σ k).hom)).comp
        (equationExtTopGenerator (originalPointStalkLinearEquations C E σ k)
          (originalPointStalkLinearEquations_regular C E σ k)) (Nat.zero_add _) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointStalkCartierPointClass,equationExtGeneratorAtIdeal,
    originalPointStalkCartierPointAugmentation,originalPointStalkMaximalQuotientIso,
    ← CategoryTheory.Abelian.Ext.comp_assoc_of_second_deg_zero,
    CategoryTheory.Abelian.Ext.mk₀_comp_mk₀,Category.assoc,Iso.hom_inv_id,
    Category.comp_id]

/-- Exact local original-cone class, from the ACTUAL κ/H augmentation and
literal extMk naturality. The coefficient is computed, not supplied. -/
private theorem originalPointStalkConeTopExt_readback (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkConeResolution C E σ k).extMk
      (originalPointStalkConeTopHom C E σ k) (C.dimension+1) rfl
      (originalPointStalkConeTopHom_closed C E σ k) =
    ((Nat.choose (C.dimension+1) 2 : ℕ) : ℤ).negOnePow •
      (((-1 : originalPointAmbientStalk C E σ k)^originalPointLaurentTopExponent C E σ k) •
        originalPointStalkCartierPointClass C E σ k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := ProjectiveResolution.mk₀_comp_extMk
    (ModuleCat.ofHom (originalPointStalkTopHom C E σ k)) (C.dimension+1) rfl
    (equationChainProjectiveResolution_top_closed _ _ _)
    (originalPointStalkConeEquationHom C E σ k)
  rw [originalPointStalkTopHom_extMk] at h
  rw [originalPointStalkCartierPointClass_readback]
  simpa only [originalPointStalkConeTopHom,
    CategoryTheory.Abelian.Ext.comp_smul,Units.smul_def] using h.symm

/-! The original arithmetic affine augmentations, on the ACTUAL Spec of the
ambient stalk. This is a pullback along a scheme morphism, not restriction
along a purported open immersion Spec(stalk). The target is a genuine
ModuleCat B of global sections; no Ab-valued stalk is upgraded by inference. -/
open ArithCoh.Archimedean.H1BaseChange

private abbrev originalPointArithmeticChart (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  standardOpen (𝓞 K) C.dimension (originalPointChart C E σ k)
private abbrev originalPointArithmeticChartAffine (k : J) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  standardOpen_isAffine (𝓞 K) C.dimension (originalPointChart C E σ k)
private def originalPointCombinedStalkScalar (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(space (𝓞 K) C.dimension, originalPointArithmeticChart C E σ k) →+*
      originalPointAmbientStalk C E σ k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointStalkScalar C E σ k).comp (originalPointAffineScalar C E σ k)

/-- Literal pullback of the original affine restriction. Its scalar ring is
B by moduleSpecΓFunctor, independently of any underlying Ab stalk. -/
private def originalPointStalkGeometricSections (k : J)
    (N : (space (𝓞 K) C.dimension).Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ModuleCat (originalPointAmbientStalk C E σ k) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (moduleSpecΓFunctor (R := originalPointAmbientStalk C E σ k)).obj
    ((Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k)))).obj
      (N.restrict (originalPointArithmeticChartAffine C E σ k).fromSpec))

private def originalPointStalkGeometricSectionMap (k : J)
    {N N' : (space (𝓞 K) C.dimension).Modules} (g : N ⟶ N') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointStalkGeometricSections C E σ k N ⟶
      originalPointStalkGeometricSections C E σ k N' :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (moduleSpecΓFunctor (R := originalPointAmbientStalk C E σ k)).map
    ((Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k)))).map
      ((Scheme.Modules.restrictFunctor
        (originalPointArithmeticChartAffine C E σ k).fromSpec).map g))

/-- The original two scalar extensions followed by the EXISTING genuine
pullback-section comparison. No new equivalence of free modules is chosen. -/
private def originalPointStalkGeometricSectionsIso (k : J)
    (N : (space (𝓞 K) C.dimension).Modules)
    [(N.restrict (originalPointArithmeticChartAffine C E σ k).fromSpec).IsQuasicoherent] :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).obj
      ((ModuleCat.extendScalars (originalPointAffineScalar C E σ k)).obj
        (ModuleCat.of _ Γ(N, originalPointArithmeticChart C E σ k))) ≅
      originalPointStalkGeometricSections C E σ k N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ModuleCat.extendScalarsComp (originalPointAffineScalar C E σ k)
    (originalPointStalkScalar C E σ k)).symm.app _ ≪≫
  (ModuleCat.extendScalars (originalPointCombinedStalkScalar C E σ k)).mapIso
    (affineOpenSectionsIso N (originalPointArithmeticChart C E σ k)
      (originalPointArithmeticChartAffine C E σ k)).symm ≪≫
  affinePullbackSectionsIso
    (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k))
    (N.restrict (originalPointArithmeticChartAffine C E σ k).fromSpec)

/-- Generator readback retains the actual sheaf pullback adjunction unit.
The displayed source is the SAME nested scalar tensor used by the P/Q
resolutions. This is stronger than agreement after point evaluation. -/
private theorem originalPointStalkGeometricSectionsIso_one_tmul (k : J)
    (N : (space (𝓞 K) C.dimension).Modules)
    [(N.restrict (originalPointArithmeticChartAffine C E σ k).fromSpec).IsQuasicoherent]
    (s : Γ(N, originalPointArithmeticChart C E σ k)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointStalkGeometricSectionsIso C E σ k N).hom
      ((1 : originalPointAmbientStalk C E σ k) ⊗ₜ
        ((1 : originalPointAffineRing C) ⊗ₜ s)) =
    affinePullbackSectionsUnit
      (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k))
      (N.restrict (originalPointArithmeticChartAffine C E σ k).fromSpec)
      ((affineOpenSectionsIso N (originalPointArithmeticChart C E σ k)
        (originalPointArithmeticChartAffine C E σ k)).inv s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← ModuleCat.extendScalarsComp_hom_app_one_tmul]
  simp only [originalPointStalkGeometricSectionsIso,Iso.trans_hom,
    Iso.symm_hom,ModuleCat.comp_apply,Iso.inv_hom_id_apply,
    Functor.mapIso_hom,ModuleCat.ExtendScalars.map_tmul]
  exact affinePullbackSectionsIso_one_tmul _ _ _

/-- The fixed arithmetic chart comparison commutes with the ACTUAL ideal
inclusion. Its underlying maps are only the original presheaf restrictions. -/
private theorem originalPointStalkChartSections_inclusion (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (moduleSpecΓFunctor (R := Γ(space (𝓞 K) C.dimension,
      originalPointArithmeticChart C E σ k))).map
        ((Scheme.Modules.restrictFunctor
          (originalPointArithmeticChartAffine C E σ k).fromSpec).map ιI) ≫
      (affineOpenSectionsIso GX (originalPointArithmeticChart C E σ k)
        (originalPointArithmeticChartAffine C E σ k)).hom =
    (affineOpenSectionsIso GI (originalPointArithmeticChart C E σ k)
      (originalPointArithmeticChartAffine C E σ k)).hom ≫
        s3bAffineSectionMap (originalPointArithmeticChart C E σ k) ιI := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  ext s
  dsimp only [affineOpenSectionsIso,originalAffineSectionsLinearIso,
    Iso.trans_hom,Functor.mapIso_hom,ModuleCat.comp_apply]
  simp only [Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictAppIso,Scheme.Modules.restrict_map,
    Iso.trans_hom,ModuleCat.comp_apply]
  simp only [← CategoryTheory.NatTrans.naturality_apply]

/-- The genuine affine pullback-section unit is natural in the original
inclusion; no caller-supplied pairing or normalization occurs. -/
private theorem originalPointStalkPullbackUnit_inclusion (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    affinePullbackSectionsUnit
      (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k))
      ((GI).restrict (originalPointArithmeticChartAffine C E σ k).fromSpec) ≫
      (ModuleCat.restrictScalars (originalPointCombinedStalkScalar C E σ k)).map
        (originalPointStalkGeometricSectionMap C E σ k ιI) =
    (moduleSpecΓFunctor (R := Γ(space (𝓞 K) C.dimension,
      originalPointArithmeticChart C E σ k))).map
      ((Scheme.Modules.restrictFunctor
        (originalPointArithmeticChartAffine C E σ k).fromSpec).map ιI) ≫
      affinePullbackSectionsUnit
        (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k))
        ((GX).restrict (originalPointArithmeticChartAffine C E σ k).fromSpec) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  dsimp only [affinePullbackSectionsUnit,originalPointStalkGeometricSectionMap]
  have hn := (ArithCoh.RelativeCanonical.affinePushforwardSectionsNatIso
    (CommRingCat.ofHom (originalPointCombinedStalkScalar C E σ k))).hom.naturality
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (originalPointCombinedStalkScalar C E σ k)))).map
        ((Scheme.Modules.restrictFunctor
          (originalPointArithmeticChartAffine C E σ k).fromSpec).map ιI))
  simp only [Functor.comp_map] at hn
  rw [Category.assoc,← hn]
  rw [← Functor.map_comp_assoc]
  rw [← (Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map (CommRingCat.ofHom
      (originalPointCombinedStalkScalar C E σ k)))).unit.naturality]
  simp only [Functor.map_comp,Functor.id_map,Category.assoc]

/-- SAME original localized ideal inclusion, now between genuine geometric
section modules. Both nested scalar units and every coefficient are retained. -/
private theorem originalPointStalkGeometricSections_inclusion (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
      (originalPointAffineIdealInclusion C E σ k) ≫
        (originalPointStalkGeometricSectionsIso C E σ k GX).hom =
    (originalPointStalkGeometricSectionsIso C E σ k GI).hom ≫
      originalPointStalkGeometricSectionMap C E σ k ιI := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a s =>
    have hs := congrArg (fun g => g
      ((affineOpenSectionsIso GI (originalPointArithmeticChart C E σ k)
        (originalPointArithmeticChartAffine C E σ k)).inv s))
      (originalPointStalkPullbackUnit_inclusion C E σ k)
    have hc := congrArg (fun g => g
      ((affineOpenSectionsIso GI (originalPointArithmeticChart C E σ k)
        (originalPointArithmeticChartAffine C E σ k)).inv s))
      (originalPointStalkChartSections_inclusion C E σ k)
    have hc' := congrArg
      (affineOpenSectionsIso GX (originalPointArithmeticChart C E σ k)
        (originalPointArithmeticChartAffine C E σ k)).inv hc
    simp only [ModuleCat.comp_apply,Iso.inv_hom_id_apply,Iso.hom_inv_id_apply] at hc'
    rw [hc'] at hs
    simpa only [originalPointAffineIdealInclusion,
      ModuleCat.ExtendScalars.map_tmul,TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul',map_smul,ModuleCat.comp_apply,
      originalPointStalkGeometricSectionsIso_one_tmul] using
      congrArg (fun v => originalPointStalkScalar C E σ k a • v) hs.symm

/-- Actual P augmentation into the just-identified geometric unit module. -/
private def originalPointStalkUnitGeometricAugmentation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).obj
      ((originalPointAffineSourceResolution C E σ k).complex.X 0) ⟶
      originalPointStalkGeometricSections C E σ k GX :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
    ((originalPointAffineSourceResolution C E σ k).π.f 0) ≫
      (originalPointStalkGeometricSectionsIso C E σ k GX).hom

/-- Actual Q augmentation into the just-identified geometric ideal module. -/
private def originalPointStalkIdealGeometricAugmentation (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).obj
      ((originalPointAffineCommonResolution C E σ k).complex.X 0) ⟶
      originalPointStalkGeometricSections C E σ k GI :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
    ((originalPointAffineCommonResolution C E σ k).π.f 0) ≫
      (originalPointStalkGeometricSectionsIso C E σ k GI).hom

/-- The literal original common r commutes with these actual geometric
augmentations. This is the square used by the Cartier cone comparison. -/
private theorem originalPointStalkGeometricAugmentation_right (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars (originalPointStalkScalar C E σ k)).map
      ((originalPointAffineRight C E σ k).f 0) ≫
        originalPointStalkUnitGeometricAugmentation C E σ k =
    originalPointStalkIdealGeometricAugmentation C E σ k ≫
      originalPointStalkGeometricSectionMap C E σ k ιI := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  dsimp only [originalPointStalkUnitGeometricAugmentation,
    originalPointStalkIdealGeometricAugmentation]
  rw [← Functor.map_comp_assoc,
    (originalPointAffineRightHom C E σ k).hom_f_zero_comp_π_f_zero,
    Functor.map_comp,Category.assoc,
    originalPointStalkGeometricSections_inclusion]

end ArithCoh.Faltings.RRPointOriginalApplication


/- CURRENT SOURCE STATUS (uncompiled): actual κ and its strict Laurent TOTAL
maps, actual common right map, actual augmentation-zero, homogeneous κr
nullhomotopy, and the signed cone coefficient map all have source bodies.
The actual point Laurent term, closedness, and its actual κ pullback to Pσ
now have source bodies. Its signed dual-cone quotient image = SAME original
normalized dfG/fG still requires a body. Nothing here asserts
trace one, a perfect finite pairing, or numerical adjunction. -/
