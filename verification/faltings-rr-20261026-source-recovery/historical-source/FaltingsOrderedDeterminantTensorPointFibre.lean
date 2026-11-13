import FaltingsSpecGammaTensor
import FaltingsOrderedInverseDeterminantPointFibre
import RequestProject.Archimedean.ThetaFamily.FamilyRigidification

/-!
# The actual ordered determinant carrier at a complex parameter point

This is the genuine constant-pointLambda tensor identification. It retains
pointLambda(E) with BOTH its H0 exterior factor and inverse H1 exterior
factor, and the inverse determinant of the ACTUAL ordered quotient fibre.
The complex-base condition is explicit. There is no assertion for a scheme
point that twists the scalar field. Neither quotient specialization nor
cohomological five-term determinant comparison is assumed in this file.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.OrderedFamily ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance orderedTensorPointHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

/-- An auxiliary coordinate on the existing H0/H1 determinant, obtained
from its proved finiteness. The original carrier is not redefined. -/
def originalPointLambdaAuxiliaryCoordinate
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    pointLambda C σ E ≃ₗ[ℂ] ℂ := by
  letI : Module.Finite ℂ (pointH C σ E 0) :=
    complexFibre_line_cohomology_finite C σ E hE 0
  letI : Module.Finite ℂ (pointH C σ E 1) :=
    complexFibre_line_cohomology_finite C σ E hE 1
  exact ArithCoh.FiniteHermitian.detLineCoordinate
    (Module.finBasis ℂ (pointH C σ E 0))
    (Module.finBasis ℂ (pointH C σ E 1))

variable (r : ℕ) (E : (complexFibre C σ).Modules)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)
  (hb : b ≫ (orderedParameters C σ r).hom = 𝟙 (Spec (CommRingCat.of ℂ)))

/-- Restriction of the actual base-pulled constant factor is the original
associated sheaf. This uses only composition and the actual base identity. -/
def orderedConstantPointLambdaPointSheafIso :
    (Scheme.Modules.pullback b).obj (orderedConstantPointLambda C σ r E) ≅
      originalPointLambdaSheaf C σ E :=
  sectionPullbackBaseIso (orderedParameters C σ r).hom b hb
    (originalPointLambdaSheaf C σ E)

/-- The actual constant-factor fibre is the original pointLambda(E), via
the canonical tilde/Gamma unit. No cohomology coordinate enters this map. -/
def orderedConstantPointLambdaPointEquiv :
    GeometricComplexPointFibre (orderedConstantPointLambda C σ r E) b ≃ₗ[ℂ]
      pointLambda C σ E :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (orderedConstantPointLambdaPointSheafIso C σ r E b hb) ≪≫
    ((tilde.toTildeΓNatIso (R := CommRingCat.of ℂ)).app
      (ModuleCat.of ℂ (pointLambda C σ E))).symm).toLinearEquiv

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hE : LocallyRankOne E)

local notation "L" => orderedConstantPointLambda C σ r E
local notation "D" => orderedQuotientInverseDeterminant C σ hSmooth r E hE
local notation "F" => Functor.obj (Scheme.Modules.pullback b) L
local notation "G" => Functor.obj (Scheme.Modules.pullback b) D

/-- The constant-factor frame is used only to certify its affine counit. -/
def orderedConstantPointLambdaPointFrame :
    F ≅ SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf := by
  refine orderedConstantPointLambdaPointSheafIso C σ r E b hb ≪≫ ?_
  change tilde (R := CommRingCat.of ℂ) (ModuleCat.of ℂ (pointLambda C σ E)) ≅ _
  exact tildeFrame (R := CommRingCat.of ℂ) (ModuleCat.of ℂ (pointLambda C σ E))
    (originalPointLambdaAuxiliaryCoordinate C σ E hE)

/-- The inverse-factor frame is the actual chosen quotient-cocycle chart,
not a newly chosen one-dimensional vector-space identification. -/
def orderedInverseDeterminantPointSheafFrame :
    G ≅ SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf :=
  pointPullbackFrameIso D b
    (orderedQuotientFrameOpen C σ hSmooth r E hE
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b).val)
    (orderedQuotientPointChartMap C σ hSmooth r E hE b
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b))
    (orderedQuotientPointChartMap_fac C σ hSmooth r E hE b
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b))
    (chartRestrictIso
      (normalDeterminantCocycle (orderedQuotientFrameOpen C σ hSmooth r E hE)
        (orderedQuotientRankFrame C σ hSmooth r E hE))
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b).val)

/-- The actual ordered insertion carrier fibre, before any identification. -/
abbrev orderedInsertionDeterminantGeometricPointFibre : ModuleCat ℂ :=
  GeometricComplexPointFibre (orderedInsertionDeterminantCarrier C σ hSmooth r E hE) b

/-- The established genuine tensor-pullback map, on the actual two factors. -/
def orderedInsertionDeterminantPointPullbackIso :
    (Scheme.Modules.pullback b).obj
      (orderedInsertionDeterminantCarrier C σ hSmooth r E hE) ≅ sheafTensor F G :=
  lineTensorPullbackIso b L D
    (orderedConstantPointLambda_locallyRankOne C σ r E hE)
    (orderedQuotientInverseDeterminant_locallyRankOne C σ hSmooth r E hE)

/-- The Gamma/tensor isomorphism on the actual pulled factors. All module
coordinates here are auxiliary and removable by specGammaTensorIso_independent. -/
def orderedInsertionDeterminantPointGammaTensorIso :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj (sheafTensor F G) ≅
      ModuleCat.of ℂ (GeometricComplexPointFibre L b ⊗[ℂ]
        orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b) := by
  exact specGammaTensorIsoOfFrames (R := CommRingCat.of ℂ) F G
    (orderedConstantPointLambdaPointFrame C σ r E b hb hE)
    (orderedInverseDeterminantPointSheafFrame C σ r E b hSmooth hE)
    ((orderedConstantPointLambdaPointEquiv C σ r E b hb).trans
      (originalPointLambdaAuxiliaryCoordinate C σ E hE))
    (orderedInverseDeterminantPointChartCoordinates C σ hSmooth r E hE b
      (orderedQuotientPointChartChosen C σ hSmooth r E hE b))

/-- The actual ordered determinant fibre is the retained original H0/H1
constant line tensor the dual top exterior of the original quotient fibre. -/
def orderedInsertionDeterminantPointEquiv :
    orderedInsertionDeterminantGeometricPointFibre C σ r E b hSmooth hE ≃ₗ[ℂ]
      (pointLambda C σ E ⊗[ℂ]
        Module.Dual ℂ (⋀[ℂ]^r (orderedQuotientGeometricPointFibre C σ r E b))) :=
  (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (orderedInsertionDeterminantPointPullbackIso C σ r E b hSmooth hE) ≪≫
    orderedInsertionDeterminantPointGammaTensorIso C σ r E b hb hSmooth hE).toLinearEquiv).trans
    (TensorProduct.congr (orderedConstantPointLambdaPointEquiv C σ r E b hb)
      (orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b))

/-- A literal pure tensor section of the actual pulled factors, returned
along the genuine tensor-pullback comparison to the actual carrier fibre. -/
def orderedInsertionDeterminantPointTensorSection
    (x : GeometricComplexPointFibre L b)
    (y : orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b) :
    orderedInsertionDeterminantGeometricPointFibre C σ r E b hSmooth hE :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (orderedInsertionDeterminantPointPullbackIso C σ r E b hSmooth hE)).inv
      (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y))

/-- Literal tensor normalization. The constant map has no cohomology basis,
and the inverse determinant map is already independent of every quotient chart. -/
theorem orderedInsertionDeterminantPointEquiv_tensorSection
    (x : GeometricComplexPointFibre L b)
    (y : orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b) :
    orderedInsertionDeterminantPointEquiv C σ r E b hb hSmooth hE
      (orderedInsertionDeterminantPointTensorSection C σ r E b hSmooth hE x y) =
    orderedConstantPointLambdaPointEquiv C σ r E b hb x ⊗ₜ[ℂ]
      orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b y := by
  let p := (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (orderedInsertionDeterminantPointPullbackIso C σ r E b hSmooth hE)
  have hp := ConcreteCategory.congr_hom p.inv_hom_id
    (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y))
  change (TensorProduct.congr (orderedConstantPointLambdaPointEquiv C σ r E b hb)
    (orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b))
    ((orderedInsertionDeterminantPointGammaTensorIso C σ r E b hb hSmooth hE).hom
      (p.hom (p.inv
        (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y))))) = _
  rw [show p.hom (p.inv
    (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y))) = _ from hp]
  have hs : (orderedInsertionDeterminantPointGammaTensorIso C σ r E b hb hSmooth hE).hom
      (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y)) =
      x ⊗ₜ[ℂ] y :=
    specGammaTensorIsoOfFrames_section (R := CommRingCat.of ℂ) F G
      (orderedConstantPointLambdaPointFrame C σ r E b hb hE)
      (orderedInverseDeterminantPointSheafFrame C σ r E b hSmooth hE)
      ((orderedConstantPointLambdaPointEquiv C σ r E b hb).trans
        (originalPointLambdaAuxiliaryCoordinate C σ E hE))
      (orderedInverseDeterminantPointChartCoordinates C σ hSmooth r E hE b
        (orderedQuotientPointChartChosen C σ hSmooth r E hE b)) x y
  exact congrArg (TensorProduct.congr
    (orderedConstantPointLambdaPointEquiv C σ r E b hb)
    (orderedInverseDeterminantPointEquiv C σ hSmooth r E hE b)) hs

end ArithCoh.Archimedean.ThetaFamily
