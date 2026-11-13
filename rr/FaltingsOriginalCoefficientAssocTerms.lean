import FaltingsOriginalRestrictionCoefficientNaturality
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.ClosedImmersion.DerivedTransport

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

-- Each inferred declaration exposes only one of the three existing components.
-- No composite target, HR object, or comparison map is redefined.
private def originalCoefficientRestrictApp (L : C.X.Modules) :=
  (Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).hom.app
    ((Scheme.Modules.pullback (pullback.fst C.f (complexArithmeticBaseMap K σ))).obj L)
run_cmd Lean.logInfo "COEFFICIENT TERMS: restriction component inferred"

private def originalCoefficientPullbackCompApp (L : C.X.Modules) :=
  (Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
    (pullback.fst C.f (complexArithmeticBaseMap K σ))).hom.app L
run_cmd Lean.logInfo "COEFFICIENT TERMS: pullback composition component inferred"

private def originalCoefficientPullbackCongrApp (L : C.X.Modules) :=
  (Scheme.Modules.pullbackCongr (complexFibreDirectIso_hom_fst C σ)).hom.app L
run_cmd Lean.logInfo "COEFFICIENT TERMS: pullback congruence component inferred"

private def originalCoefficientAssoc (L : C.X.Modules) :=
  (Category.assoc (originalCoefficientRestrictApp C σ L)
    (originalCoefficientPullbackCompApp C σ L)
    (originalCoefficientPullbackCongrApp C σ L)).symm
run_cmd Lean.logInfo "COEFFICIENT TERMS: exact associativity proof inferred"

#print axioms originalCoefficientRestrictApp
#print axioms originalCoefficientPullbackCompApp
#print axioms originalCoefficientPullbackCongrApp
#print axioms originalCoefficientAssoc
end ArithCoh.Faltings.RiemannRochConstruction
