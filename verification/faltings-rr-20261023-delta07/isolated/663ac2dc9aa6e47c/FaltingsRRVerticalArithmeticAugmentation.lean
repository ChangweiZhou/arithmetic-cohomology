import FaltingsRRActualCanonicalModelCore
import FaltingsRRVerticalModelDualIndices
import FaltingsRROriginalCommonCechH1Naturality
import RequestProject.SerreLambda.CommonCechSourceModelHomotopy


/- Exact304 original augmentation declaration-boundary prefix. -/
set_option stderrAsMessages false
set_option Elab.async false
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction

section ActualAugmentation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L'))

#eval IO.eprintln "BEGIN augmentation actualCanonicalModelH0_naturality"

theorem actualCanonicalModelH0_naturality (x : TwoTermH0 M.d) :
    actualCanonicalModelH0 C N ((commonCechSourceModelMap C f M N).H0map x) =
      cohomologyLinearMap (baseHom C.f) f 0 (actualCanonicalModelH0 C M x) := by
  have h := H0map_eq_of_homotopy
    (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f))
  have hx := LinearMap.congr_fun h x
  change N.toC.H0map ((commonCechSourceModelMap C f M N).H0map x) =
    (commonCechTruncationMap C f).H0map (M.toC.H0map x) at hx
  change commonCechTruncationH0 C L'
      (N.toC.H0map ((commonCechSourceModelMap C f M N).H0map x)) = _
  rw [hx]
  exact commonCechTruncationH0_naturality C f (M.toC.H0map x)

#eval IO.eprintln "BEGIN augmentation actualCanonicalModelH1_naturality"

theorem actualCanonicalModelH1_naturality (x : TwoTermH1 M.d) :
    actualCanonicalModelH1 C hL' N ((commonCechSourceModelMap C f M N).H1map x) =
      cohomologyLinearMap (baseHom C.f) f 1 (actualCanonicalModelH1 C hL M x) := by
  have h := H1map_eq_of_homotopy
    (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f))
  simp only [TwoTermHom.H1map_comp] at h
  have hx := LinearMap.congr_fun h x
  change N.toC.H1map ((commonCechSourceModelMap C f M N).H1map x) =
    (commonCechTruncationMap C f).H1map (M.toC.H1map x) at hx
  change commonCechTruncationH1 C L' hL'
      (N.toC.H1map ((commonCechSourceModelMap C f M N).H1map x)) = _
  rw [hx]
  exact commonCechTruncationH1_naturality C f hL hL' (M.toC.H1map x)

#eval IO.eprintln "BEGIN augmentation actualCanonicalModelH1Free"

def actualCanonicalModelH1Free := actualTorsionFreeEquiv (actualCanonicalModelH1 C hL M)

#eval IO.eprintln "BEGIN augmentation actualCanonicalModelH1Free_naturality"

theorem actualCanonicalModelH1Free_naturality (x : integralH1Free M.d) :
    actualCanonicalModelH1Free C hL' N
        (actualTorsionFreeMap (commonCechSourceModelMap C f M N).H1map x) =
      actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)
        (actualCanonicalModelH1Free C hL M x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L' 1)).mkQ
        (actualCanonicalModelH1 C hL' N ((commonCechSourceModelMap C f M N).H1map x)) = _
    rw [actualCanonicalModelH1_naturality C hL hL' f M N]
    rfl

#eval IO.eprintln "BEGIN augmentation actualCanonicalModelH0CokernelEquiv"

def actualCanonicalModelH0CokernelEquiv :
    (TwoTermH0 N.d ⧸ LinearMap.range (commonCechSourceModelMap C f M N).H0map) ≃ₗ[𝓞 K]
      HR (baseHom C.f) L' 0 ⧸ LinearMap.range (cohomologyLinearMap (baseHom C.f) f 0) :=
  actualCokernelEquivOfSquare _ _ (actualCanonicalModelH0 C M) (actualCanonicalModelH0 C N)
    (actualCanonicalModelH0_naturality C f M N)

#eval IO.eprintln "BEGIN augmentation actualCanonicalModelH1FreeCokernelEquiv"

def actualCanonicalModelH1FreeCokernelEquiv :
    (integralH1Free N.d ⧸
      LinearMap.range (actualTorsionFreeMap (commonCechSourceModelMap C f M N).H1map)) ≃ₗ[𝓞 K]
      (HR (baseHom C.f) L' 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L' 1)) ⧸
        LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)) :=
  actualCokernelEquivOfSquare _ _ (actualCanonicalModelH1Free C hL M)
    (actualCanonicalModelH1Free C hL' N) (actualCanonicalModelH1Free_naturality C hL hL' f M N)

end ActualAugmentation

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "AUGMENTATION BODY COMPLETE"
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH0_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH0_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1Free
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1Free
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1Free_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1Free_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH0CokernelEquiv
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH0CokernelEquiv
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1FreeCokernelEquiv
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCanonicalModelH1FreeCokernelEquiv
#eval IO.eprintln "AUGMENTATION AUDIT COMPLETE"
