import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatiblePointRow
import FaltingsRRActualArithmeticPointDeterminant04
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-! SOURCE ONLY / UNCOMPILED. Final original middle determinant receiver.
The same original tensor/product map, compatible finite model, point H0/full-H1
maps, and fixed coordinate cores occur on both sides. No isometry, scalar,
or cohomology square is a parameter. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped Classical TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.FiniteHermitian ArithCoh.DRR.Divisor
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion
local macro "middlePointOwner%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointDeterminant04
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (M : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (twistDown E.ι N)))
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "T" => curveInsertionExact C₀ E N hN
local notation "B" => curveInsertionMiddleModel C₀ E N hN M
local notation "Q₀" => TwoTermH0 (commonCechTruncation C₀ (restrictQuot E.ι N))
local instance : Module.Projective (𝓞 K) Q₀ := curveInsertionQuotientH0_projective C₀ E N hN
local instance : Module.Finite (𝓞 K) Q₀ := curveInsertionQuotientH0_finite C₀ E N hN
local instance : Subsingleton (TwoTermH1 (commonCechTruncation C₀ (restrictQuot E.ι N))) :=
  curveInsertionQuotientH1_subsingleton C₀ E N hN
variable (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
  (b0 : IntegralDeterminantData (𝓞 K) K (M.P0 × (TwoTermH0 (commonCechTruncation (C.toProjectiveFlatRelativeCurve) (restrictQuot E.ι N)))))
local notation "p₀" => integralDeterminantData (𝓞 K) K M.P0
local notation "c₀" => curveInsertionQuotientData C₀ E N hN
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) M.P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) M.P1
local notation "VQ" => complexTerm (R := 𝓞 K) (K := K) Q₀
local notation "VB" => complexTerm (R := 𝓞 K) (K := K) (M.P0 × Q₀)
local instance : InnerProductSpace.Core ℂ V₀ :=
  (middlePointOwner% originalFiniteCoordinateCore) (complexTermBasis p₀)
local instance : InnerProductSpace.Core ℂ V₁ :=
  (middlePointOwner% originalFiniteCoordinateCore) (complexTermBasis p1)
local instance : InnerProductSpace.Core ℂ VQ :=
  (middlePointOwner% originalFiniteCoordinateCore) (complexTermBasis c₀)
local instance : InnerProductSpace.Core ℂ VB :=
  (middlePointOwner% originalFiniteCoordinateCore) (complexTermBasis b0)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup VQ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup VB := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ VQ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ VB := InnerProductSpace.ofCore _
local notation "d" => complexDifferential (K := K) M.d
local notation "e" => complexDifferential (K := K) (ExtensionModel.finiteExtension T M)
local notation "eB₀" => originalRRFiniteModelPointH0 C₀ N hN B σ
local notation "eB₁" => originalRRFiniteModelPointH1 C₀ N hN B σ

/-- The original middle exterior coordinate contracts to the SAME original
finite-middle HR coordinate. This is the literal receiver used by
originalArithmeticInsertion_point, including the independent middle frame. -/
theorem originalCompatibleMiddle_point :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCompatibleMiddleExterior M p1 b0).trans
      ((cohomologyContraction (middleDifferential d e)).trans
        (cohomologyExteriorTransport
          (originalCompatiblePointH0Middle C E N hN M σ)
          (originalCompatiblePointH1Middle C E N hN M σ))) =
    (originalIntegralCohomologyCoordinate b0 p1 (B).d).trans
      (cohomologyExteriorTransport eB₀ eB₁) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hpoint :
      (cohomologyExteriorTransport (originalCompatibleProductH0 T M)
        (originalCompatibleProductH1 T M)).trans
        (cohomologyExteriorTransport eB₀ eB₁) =
      cohomologyExteriorTransport
        (originalCompatiblePointH0Middle C E N hN M σ)
        (originalCompatiblePointH1Middle C E N hN M σ) := by
    have h := (middlePointOwner% originalCohomologyTransport_conjugate)
      (Module.finBasis ℂ (TwoTermH0 (middleDifferential d e)))
      (Module.finBasis ℂ (TwoTermH1 (middleDifferential d e)))
      (LinearEquiv.refl ℂ (TwoTermH0 (middleDifferential d e)))
      (LinearEquiv.refl ℂ (TwoTermH1 (middleDifferential d e)))
      eB₀ eB₁ (originalCompatibleProductH0 T M) (originalCompatibleProductH1 T M)
    simpa only [LinearEquiv.refl_symm, LinearEquiv.refl_trans,
      cohomologyExteriorTransport_refl, originalCompatiblePointH0Middle,
      originalCompatiblePointH1Middle] using h.symm
  apply LinearEquiv.ext
  intro x
  have hprod := LinearEquiv.congr_fun (originalCompatibleProduct_contraction T M)
    (originalCompatibleLeftExterior b0 p1 x)
  simp only [LinearEquiv.trans_apply] at hprod
  simp only [originalCompatibleMiddleExterior, LinearEquiv.trans_apply]
  rw [← LinearEquiv.congr_fun hpoint]
  change cohomologyExteriorTransport eB₀ eB₁
    (cohomologyExteriorTransport (originalCompatibleProductH0 T M)
      (originalCompatibleProductH1 T M)
      (cohomologyContraction (middleDifferential d e)
        (cohomologyExteriorTransport originalComplexProduct (LinearEquiv.refl ℂ V₁)
          (originalCompatibleLeftExterior b0 p1 x)))) =
    cohomologyExteriorTransport eB₀ eB₁
      (cohomologyContraction (complexDifferential (K := K) (B).d)
        (originalCompatibleLeftExterior b0 p1 x))
  exact congrArg (cohomologyExteriorTransport eB₀ eB₁) hprod

end ArithCoh.Faltings.RiemannRochConstruction
