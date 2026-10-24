import FaltingsOriginalCoefficientHomRules

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

-- Each declaration applies naturality to one already-existing transformation.
-- In particular no whiskered transformation, pasted iso or composite is built.
private def originalCoefficientRestrict_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  (Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).hom.naturality
    ((Scheme.Modules.pullback (pullback.fst C.f (complexArithmeticBaseMap K σ))).map u)
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COEFFICIENT COMPONENT: restriction naturality inferred"
  err.flush

private def originalCoefficientPullbackComp_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  (Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
    (pullback.fst C.f (complexArithmeticBaseMap K σ))).hom.naturality u
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COEFFICIENT COMPONENT: pullback composition naturality inferred"
  err.flush

private def originalCoefficientPullbackCongr_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  (Scheme.Modules.pullbackCongr (complexFibreDirectIso_hom_fst C σ)).hom.naturality u
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COEFFICIENT COMPONENT: pullback congruence naturality inferred"
  err.flush

#print axioms originalCoefficientRestrict_naturality
#print axioms originalCoefficientPullbackComp_naturality
#print axioms originalCoefficientPullbackCongr_naturality
end ArithCoh.Faltings.RiemannRochConstruction
