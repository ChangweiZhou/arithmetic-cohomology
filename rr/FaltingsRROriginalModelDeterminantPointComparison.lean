import FaltingsRRActualFinitePointModelComparison
import RequestProject.SerreLambda.IntegralModelDeterminant
import FaltingsRRActualArithmeticPointDeterminant04

/-! SOURCE ONLY / UNCOMPILED. The literal determinant comparison of two
finite projective models over the SAME original common Cech truncation
acts as the identity on the original complex HR determinant. This is the
independent-middle map needed by the original arithmetic insertion; it
introduces no alternative lambda coordinate or cohomology comparison. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped Classical TensorProduct
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
local macro "modelPointCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointDeterminant04
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section SameTruncation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
variable (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
  (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
  (q1 : IntegralDeterminantData (𝓞 K) K N.P1)
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) M.P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) M.P1
local notation "W₀" => complexTerm (R := 𝓞 K) (K := K) N.P0
local notation "W₁" => complexTerm (R := 𝓞 K) (K := K) N.P1
local instance : InnerProductSpace.Core ℂ V₀ :=
  (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p0)
local instance : InnerProductSpace.Core ℂ V₁ :=
  (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p1)
local instance : InnerProductSpace.Core ℂ W₀ :=
  (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q0)
local instance : InnerProductSpace.Core ℂ W₁ :=
  (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q1)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _
local notation "eM₀" => originalRRFiniteModelPointH0 C L hL M σ
local notation "eM₁" => originalRRFiniteModelPointH1 C L hL M σ
local notation "eN₀" => originalRRFiniteModelPointH0 C L hL N σ
local notation "eN₁" => originalRRFiniteModelPointH1 C L hL N σ

/-- Readback of the existing modelDeterminantComparison on the SAME
original H0 and FULL H1 carriers. The only scalar/sign information comes
from the accepted integral transport; no comparison scalar is supplied. -/
theorem originalModelDeterminantComparison_point :
    ((modelDeterminantComparison M N p0 p1 q0 q1).baseChange (𝓞 K) ℂ _ _).trans
      ((originalIntegralCohomologyCoordinate q0 q1 N.d).trans
        (cohomologyExteriorTransport eN₀ eN₁)) =
    (originalIntegralCohomologyCoordinate p0 p1 M.d).trans
      (cohomologyExteriorTransport eM₀ eM₁) := by
  let f := projectiveModel_comparison M N
  let hf := projectiveModel_comparison_isQuasiIso M N
  let fC := originalComplexConeHom (K := K) f
  let hfC := originalComplexConeHom_isQuasiIso f hf
  let f0 := LinearEquiv.ofBijective fC.H0map hfC.1
  let f1 := LinearEquiv.ofBijective fC.H1map hfC.2
  have hpoint : (cohomologyExteriorTransport f0 f1).trans
      (cohomologyExteriorTransport eN₀ eN₁) =
      cohomologyExteriorTransport eM₀ eM₁ := by
    let a := Module.finBasis ℂ (TwoTermH0 (complexDifferential (K := K) M.d))
    let b := Module.finBasis ℂ (TwoTermH1 (complexDifferential (K := K) M.d))
    apply LinearEquiv.ext
    intro x
    rw [← topLineVector_spans a b x]
    simp only [LinearEquiv.trans_apply, map_smul]
    congr 1
    rw [topLineVector_transport, topLineVector_transport, topLineVector_transport]
    have h0 : (a.map f0).map eN₀ = a.map eM₀ := by
      apply Basis.eq_of_apply_eq
      intro i
      exact originalRRFiniteModelPointH0_comparison C L hL M N σ (a i)
    have h1 : (b.map f1).map eN₁ = b.map eM₁ := by
      apply Basis.eq_of_apply_eq
      intro i
      exact originalRRFiniteModelPointH1_comparison C L hL M N σ (b i)
    rw [h0, h1]
  have htransport := originalTwoTermTransport_topCohomology p0 p1 q0 q1 f hf
  change ((twoTermDetTransport p0 p1 q0 q1 f hf).baseChange (𝓞 K) ℂ _ _).trans
    ((originalIntegralCohomologyCoordinate q0 q1 N.d).trans
      (cohomologyExteriorTransport eN₀ eN₁)) = _
  rw [← LinearEquiv.trans_assoc, htransport, LinearEquiv.trans_assoc, hpoint]

end SameTruncation

section CanonicalTarget
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
variable (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "N" => commonCechFiniteModel C₀ L hL
local notation "q₀" => integralDeterminantData (𝓞 K) K (N).P0
local notation "q₁" => integralDeterminantData (𝓞 K) K (N).P1
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) M.P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) M.P1
local instance : InnerProductSpace.Core ℂ V₀ :=
  (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p0)
local instance : InnerProductSpace.Core ℂ V₁ :=
  (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p1)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _

/-- Specialization to the already fixed canonical original point lambda.
This is precisely the independent-middle comparison in arithmetic insertion. -/
theorem originalModelDeterminantComparison_canonical_point :
    ((modelDeterminantComparison M N p0 p1 q₀ q₁).baseChange (𝓞 K) ℂ _ _).trans
      (originalArithmeticPointLambdaEquiv C L hL σ) =
    (originalIntegralCohomologyCoordinate p0 p1 M.d).trans
      (cohomologyExteriorTransport
        (originalRRFiniteModelPointH0 C₀ L hL M σ)
        (originalRRFiniteModelPointH1 C₀ L hL M σ)) := by
  rw [originalArithmeticPointLambdaEquiv_cohomologyCoordinate]
  exact originalModelDeterminantComparison_point C₀ L hL M N σ p0 p1 q₀ q₁

end CanonicalTarget
end ArithCoh.Faltings.RiemannRochConstruction
