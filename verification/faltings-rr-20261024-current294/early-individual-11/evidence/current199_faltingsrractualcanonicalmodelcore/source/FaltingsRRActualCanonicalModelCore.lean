import RequestProject.SerreLambda.CommonCechFiniteModel
import FaltingsRiemannRochBaseChange

/- shared original finite-model augmentation core. The two public
maps below are the byte-identical original definitions. No free cohomology
identification, metric, or naturality assumption is added. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L : C.X.Modules}
  (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))

#eval IO.eprintln "CANONICAL_MODEL_CORE before original H0/H1 definitions"

def actualCanonicalModelH0 : TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0 :=
  (LinearEquiv.ofBijective M.toC.H0map M.quasiIso.1).trans (commonCechTruncationH0 C L)

def actualCanonicalModelH1 : TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 :=
  (LinearEquiv.ofBijective M.toC.H1map M.quasiIso.2).trans
    (commonCechTruncationH1 C L hL)

#eval IO.eprintln "CANONICAL_MODEL_CORE declarations complete"
#print axioms actualCanonicalModelH0
#print axioms actualCanonicalModelH1

end ArithCoh.Faltings.RiemannRochConstruction
