import FaltingsOriginalCoefficientAssocTerms

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
local macro "coefficientRestrictApp%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientAssocTerms
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientRestrictApp)
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

-- Inferred applications of existing projection rules, not a supplied large
-- equality target. Every iso argument is the literal existing one.
private def originalCoefficientObjectHom (L : C.X.Modules) :=
  Iso.trans_hom
    ((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
      (directComplexLine C σ L))
    (complexLineDirectBaseChangeIso C σ L)
run_cmd Lean.logInfo "COEFFICIENT HOM RULES: original object-iso projection inferred"

private def originalCoefficientBaseChangeHom (L : C.X.Modules) :=
  Iso.trans_hom
    ((Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
      (pullback.fst C.f (complexArithmeticBaseMap K σ))).app L)
    ((Scheme.Modules.pullbackCongr (complexFibreDirectIso_hom_fst C σ)).app L)
run_cmd Lean.logInfo "COEFFICIENT HOM RULES: original base-change projection inferred"

private def originalCoefficientDirect_components (L : C.X.Modules) :=
  (originalCoefficientObjectHom C σ L).trans
    (congrArg (fun v => coefficientRestrictApp% C σ L ≫ v)
      (originalCoefficientBaseChangeHom C σ L))
run_cmd Lean.logInfo "COEFFICIENT HOM RULES: original direct wrapper composed"

#print axioms originalCoefficientObjectHom
#print axioms originalCoefficientBaseChangeHom
#print axioms originalCoefficientDirect_components
end ArithCoh.Faltings.RiemannRochConstruction
