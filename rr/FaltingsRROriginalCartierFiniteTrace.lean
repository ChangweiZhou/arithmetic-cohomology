import FaltingsRROriginalIdealSerrePairingNaturality
import RequestProject.SerreLambda.CommonTwistFiniteTraceNaturality
import RequestProject.SerreLambda.CommonTwistSerreRoof

/-! SOURCE ONLY / UNCOMPILED. The original I -> O common-resolution
trace, attached to the SAME official original-point S6 pairing. The only
homotopy used here is the previously proved finite-model lift comparison;
it identifies cohomology and does not define or alter a cone pairing.
No point normalization, trace row, scalar or commuting-square premise is
imported. This lower owner is independent of the final point-trace owners. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.ComplexComparison
open scoped Classical TensorProduct
local macro "cartierFiniteIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalIdealSerrePairingNaturality
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierFiniteHomotopy%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualConeScalarExtension
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "M" => commonCechFiniteModel C₀ I hI
local notation "S" => arithmeticSerreTarget C I hI
local notation "N" => arithmeticSerreTargetFiniteModel C I hI
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map u
local notation "c" => (C.codimension : ℤ)
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
local instance : (G).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO

/-- Actual geometric target lift into the common omega-dual Laurent total.
Its geometric right projection is still the original SI Cech augmentation. -/
def originalCartierFiniteDualLift :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    serreTranslatedFiniteModel N c ⟶
      commonTwistDualTotalCech R C.dimension F G f C.dimension_pos :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  arithmeticSerreGeometricModelLift C I hI N ≫
    arithmeticSerreGeometricRoofLeft C I hI ≫
      commonTwistDualCechLeft R C.dimension F G f C.dimension_pos

/-- Actual common source lift, with its existing original Cech homotopy. -/
abbrev originalCartierFinitePrimalLift :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  arithmeticCommonTwistModelLift C I O hI hO u M

/-- Read the same common trace in the actual finite negative-transpose
coordinates. No trace map is transported through a chosen perfect form. -/
def originalCartierFiniteTranslatedTrace :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    serreTranslatedFiniteModel N c ⟶
      (twoTermCochain (DRR.dualD (M).d)).extend (ComplexShape.embeddingUpIntGE c) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalCartierFiniteDualLift C E ≫
    arithmeticCommonTwistFiniteTrace C I O hI hO u M ≫
      (finiteModelShiftedDualTwoTermIsoAt M C.dimension C.codimension
        (by have h := C.codimension_add_one; omega)).hom

def originalCartierFiniteTrace :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermHom (N).d (DRR.dualD (M).d) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  twoTermHomOfCochainMap (twoTermMapOfExtension c
    (originalCartierFiniteTranslatedTrace C E))

/-- This is a specialization of the existing common left-trace homotopy,
not a new or freely chosen naturality homotopy on the two Cartier cones. -/
def originalCartierFiniteTrace_geometric_homotopy :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermHomotopy (originalCartierFiniteTrace C E)
      (arithmeticSerreGeometricModelTrace C I hI M N) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let H := (arithmeticCommonTwistFiniteTrace_left C I O hI hO u M).some
  let H' := (H.compLeft (arithmeticSerreGeometricModelLift C I hI N ≫
    arithmeticSerreGeometricRoofLeft C I hI)).compRight
      (finiteModelShiftedDualTwoTermIsoAt M C.dimension C.codimension
        (by have h := C.codimension_add_one; omega)).hom
  have H'' : Homotopy (originalCartierFiniteTranslatedTrace C E)
      (arithmeticSerreGeometricModelTranslatedTrace C I hI M N) := by
    simpa only [originalCartierFiniteTranslatedTrace,originalCartierFiniteDualLift,
      arithmeticSerreGeometricModelTranslatedTrace,Category.assoc] using H'
  exact twoTermHomotopyOfCochainHomotopy (twoTermMapOfExtension_homotopy c H'')

/-- Original finite source coordinates, before scalar extension. -/
def originalCartierFinitePrimalTerm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (M).P1 →ₗ[R]
    (commonTwistTotalCech R C.dimension F G f C.dimension_pos).X 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((originalCartierFinitePrimalLift C E).f 1).hom.comp
    (((twoTermCochain (M).d).extendXIso ComplexShape.embeddingUpNat
      (i := 1) (by rfl)).inv.hom)

/-- Original finite SI degree-zero coordinates, in dual total degree c. -/
def originalCartierFiniteDualTerm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (N).P0 →ₗ[R]
    (commonTwistDualTotalCech R C.dimension F G f C.dimension_pos).X c :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((originalCartierFiniteDualLift C E).f c).hom.comp
    (((twoTermCochain (N).d).extendXIso (ComplexShape.embeddingUpIntGE c)
      (i := 0) (by simp)).inv.hom)

/-- Exact all-column trace of those two actual lifts. The source/target
coordinate maps are unsigned; the negative transpose stays in the differential. -/
theorem originalCartierFiniteTrace_evaluation (y : (N).P0) (x : (M).P1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierFiniteTrace C E).f0 y x =
      localTotPairing (commonTwistPolyData R C.dimension F G f C.dimension_pos)
        c (originalCartierFiniteDualTerm C E y).val
          (originalCartierFinitePrimalTerm C E x).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hext := congrArg (fun t => t.f c)
    (twoTermMapOfExtension_map c (originalCartierFiniteTranslatedTrace C E))
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) (by simp)] at hext
  have hcoord := congrArg (fun t =>
    ((twoTermCochain (DRR.dualD (M).d)).extendXIso
      (ComplexShape.embeddingUpIntGE c) (i := 0) (by simp)).hom.hom
      (t.hom (((twoTermCochain (N).d).extendXIso
        (ComplexShape.embeddingUpIntGE c) (i := 0) (by simp)).inv.hom y))) hext
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,
    ← ModuleCat.comp_apply,Iso.inv_hom_id,Iso.hom_inv_id,ModuleCat.id_apply] at hcoord
  change (originalCartierFiniteTrace C E).f0 y = _ at hcoord
  rw [hcoord]
  have hc : (C.dimension : ℤ)-1=c := by have h := C.codimension_add_one; omega
  simp only [← hc] at *
  simp only [originalCartierFiniteTranslatedTrace,originalCartierFiniteDualTerm,
    originalCartierFinitePrimalTerm,arithmeticCommonTwistFiniteTrace,
    commonTwistTotalTraceMap,HomologicalComplex.comp_f,ModuleCat.comp_apply,
    finiteModelShiftedDualTwoTermIsoAt,finiteModelShiftedDualTwoTermIso,
    twoTermComplexIsoOfCoordinates,twoTermCoordinateIso,dif_pos,
    finiteModelOrdinaryReversedSourceIso,finiteModelShiftedDualSourceIso,
    finiteModelDualInputIso,dualCxMap,GradedCx.toDualCx,localTotTraceMap,
    LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply,
    ← ModuleCat.comp_apply,Iso.inv_hom_id,ModuleCat.id_apply]
  rfl

section Complex
variable (σ : K →+* ℂ)
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "Tσ" => originalComplexConeHom (K := K) (originalCartierFiniteTrace C E)
local notation "TGσ" => originalComplexConeHom (K := K)
  (arithmeticSerreGeometricModelTrace C I hI M N)
local notation "eI₁" => originalRRFiniteModelPointH1 C₀ I hI M σ
local notation "eS₀" => originalRRFiniteModelPointH0 C₀ S
  (arithmeticSerreTarget_locallyRankOne C I hI) N σ

private theorem originalCartierFiniteTrace_complex_H0
    (y : TwoTermH0 (complexDifferential (K := K) (N).d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Tσ).H0map y = (originalS3BComplexTrace C I hI σ).H0map y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let HK := (cartierFiniteHomotopy% originalConeScalarExtensionHomotopy)
    (F := K) (originalCartierFiniteTrace_geometric_homotopy C E)
  let HC := (cartierFiniteHomotopy% originalConeScalarExtensionHomotopy) (F := ℂ) HK
  have heq : (Tσ).H0map y = (TGσ).H0map y := by
    simpa only [originalComplexConeHom,originalConeScalarExtensionHom] using
      LinearMap.congr_fun (H0map_eq_of_homotopy HC) y
  exact heq.trans ((cartierFiniteIso% idealSerreGeometricTrace_H0) C I hI σ y)

/-- The SAME original point pairing on original HR, evaluated on an
arbitrary finite-model cycle and arbitrary FULL H1 representative. -/
theorem originalCartierFiniteTrace_pointPairing1
    (y : TwoTermH0 (complexDifferential (K := K) (N).d))
    (x : ℂ ⊗[K] (K ⊗[R] (M).P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing1 C I hI σ (eS₀ y)
      (eI₁ (Submodule.Quotient.mk x)) =
    originalComplexDualTerm σ (M).P1 ((Tσ).f0 y.val) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change originalComplexDualH0 σ (M).d
    ((originalS3BComplexTrace C I hI σ).H0map y) (Submodule.Quotient.mk x) = _
  rw [← originalCartierFiniteTrace_complex_H0 C E σ y,
    originalComplexDualH0_evaluation]
  rfl
end Complex
end ArithCoh.Faltings.RiemannRochConstruction
