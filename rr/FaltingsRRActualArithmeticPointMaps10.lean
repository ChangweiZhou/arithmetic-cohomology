import FaltingsRRActualArithmeticPointHelpers06
import RequestProject.RelativeCanonical.LCIAtlasCore
import RequestProject.SerreLambda.ArithmeticLambdaLineData
import FaltingsRRActualIntegralConeExterior
import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualCompatiblePointContraction
import FaltingsRRActualIntegralPointCohomology

/-! CHECKED COMPONENT SOURCE ASSEMBLY. Actual original arithmetic lambda
to original complex HR determinant. The auxiliary cochain inner products
below only select splittings for the EXISTING basis-independent cohomology
determinant map. They are never used as Faltings norms or Haar densities. -/
noncomputable section
set_option autoImplicit false
set_option maxErrors 1
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

/- Exact private-owner name dispatch only; no helper is redefined here. -/
local macro "originalFiniteCoordinateCore" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalFiniteCoordinateCore))

local macro "originalArithmeticPointH0Basis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH0Basis))

local macro "originalArithmeticPointH1Basis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH1Basis))

local macro "originalArithmeticPointABasis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointABasis))

local macro "originalArithmeticPointBBasis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointBBasis))

local macro "originalArithmeticPointRank0" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank0))

local macro "originalArithmeticPointRank1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank1))

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local notation "M" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
set_option quotPrecheck false in
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
set_option quotPrecheck false in
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
set_option quotPrecheck false in
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
set_option quotPrecheck false in
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
set_option quotPrecheck false in
local notation "d" => complexDifferential (K := K) (M).d
local notation "e₀" => originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "e₁" => originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "H₀" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 0
local notation "H₁" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 1

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticExteriorToPointLambda"

/-- The actual finite exterior line contracts to the original geometric HR
line. The two rank rewrites are derived from actual bases, not RR premises. -/
def originalArithmeticExteriorToPointLambda :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    DetLine (p₀).rank (p₁).rank V₀ V₁ ≃ₗ[ℂ]
      pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior ENTER"
    err.flush
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior SCOPES_READY"
    err.flush
  have h0 : (p₀).rank = Module.finrank ℂ H₀ + Module.finrank ℂ (A d) :=
    originalArithmeticPointRank0 C L hL σ
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior RANK0_READY"
    err.flush
  have h1 : (p₁).rank = Module.finrank ℂ H₁ + Module.finrank ℂ (A d) :=
    originalArithmeticPointRank1 C L hL σ
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior RANK1_READY"
    err.flush
  let eFinite :
      DetLine (Module.finrank ℂ H₀ + Module.finrank ℂ (A d))
        (Module.finrank ℂ H₁ + Module.finrank ℂ (A d)) V₀ V₁ ≃ₗ[ℂ]
        DetLine (Module.finrank ℂ H₀) (Module.finrank ℂ H₁)
          (H0 d) (V₁ ⧸ LinearMap.range d) :=
    cohomologyDeterminantEquiv (V := V₀) (W := V₁)
      (p := Module.finrank ℂ H₀) (q := Module.finrank ℂ H₁)
      (r := Module.finrank ℂ (A d)) d
      (originalArithmeticPointH0Basis C L hL σ) (originalArithmeticPointH1Basis C L hL σ)
      (originalArithmeticPointABasis C L hL σ) (originalArithmeticPointBBasis C L hL σ)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior FINITE_MAP_READY"
    err.flush
  let ePoint :
      DetLine (Module.finrank ℂ H₀) (Module.finrank ℂ H₁)
        (H0 d) (V₁ ⧸ LinearMap.range d) ≃ₗ[ℂ]
        pointLambda C.toProjectiveFlatRelativeCurve σ
          (complexLine C.toProjectiveFlatRelativeCurve σ L) :=
    detLineMap (n := Module.finrank ℂ H₀) (m := Module.finrank ℂ H₁)
      (show (H0 d) ≃ₗ[ℂ] H₀ from e₀)
      (show (V₁ ⧸ LinearMap.range d) ≃ₗ[ℂ] H₁ from e₁)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior POINT_MAP_READY"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior DEGREE_TRANSPORT_BEGIN"
    err.flush
  let eOriginal :
      DetLine (p₀).rank (p₁).rank V₀ V₁ ≃ₗ[ℂ]
        pointLambda C.toProjectiveFlatRelativeCurve σ
          (complexLine C.toProjectiveFlatRelativeCurve σ L) :=
    Eq.mpr
      (congrArg
        (fun n : ℕ => DetLine n (p₁).rank V₀ V₁ ≃ₗ[ℂ]
          pointLambda C.toProjectiveFlatRelativeCurve σ
            (complexLine C.toProjectiveFlatRelativeCurve σ L)) h0)
      (Eq.mpr
        (congrArg
          (fun m : ℕ =>
            DetLine (Module.finrank ℂ H₀ + Module.finrank ℂ (A d)) m V₀ V₁ ≃ₗ[ℂ]
              pointLambda C.toProjectiveFlatRelativeCurve σ
                (complexLine C.toProjectiveFlatRelativeCurve σ L)) h1)
        (eFinite.trans ePoint))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT exterior DEGREE_TRANSPORT_RETURNED"
    err.flush
  exact eOriginal

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointLambdaEquiv"

/-- Fixed canonical map needed by the actual DRR insertion/Serre composite.
This is not defined by the desired norm identity or by a chosen scalar. -/
def originalArithmeticPointLambdaEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    (ℂ ⊗[𝓞 K] arithmeticLambdaLine C L hL) ≃ₗ[ℂ]
      pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  exact
    (integralExteriorCoordinate p₀ p₁).trans
      (originalArithmeticExteriorToPointLambda C L hL σ)

#eval IO.eprintln "ARITHMETIC_POINT two public map declarations returned"

end ArithCoh.Faltings.RiemannRochConstruction
