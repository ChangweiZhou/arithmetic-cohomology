import FaltingsOriginalCoefficientComponentNaturality
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
local macro "coefficientComponent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientComponentNaturality
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COMP MAP: exact header reached"
  err.flush
private def originalCoefficient_compMap
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  Functor.comp_map
    (Scheme.Modules.pullback (pullback.fst C.f (complexArithmeticBaseMap K σ)))
    (Scheme.Modules.pullback (complexFibreDirectIso C σ).hom) u
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COMP MAP: original functor map rule inferred"
  err.flush
private def originalCoefficient_compMap_postcomp
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  congrArg
    (fun v => v ≫ (Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
      (pullback.fst C.f (complexArithmeticBaseMap K σ))).hom.app L')
    (originalCoefficient_compMap C σ u)
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COMP MAP: exact postcomposition inferred"
  err.flush
private def originalCoefficient_compMap_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') :=
  (originalCoefficient_compMap_postcomp C σ u).symm.trans
    ((coefficientComponent% originalCoefficientPullbackComp_naturality) C σ u)
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "COMP MAP: exact naturality transitivity inferred"
  err.flush
#print axioms originalCoefficient_compMap
#print axioms originalCoefficient_compMap_postcomp
#print axioms originalCoefficient_compMap_naturality
end ArithCoh.Faltings.RiemannRochConstruction
