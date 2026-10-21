import LocalSourceAssemblyCoreClosureLocalization
import ActualThetaKummerSourceTypes

/-! Bind the constructed whole global core localization to the LITERAL original
underlined local curve's function closure. Their elliptic curves agree because
the ORIGINAL supplied cover X-underlined -> X_K includes that equality. We use
only equality transport along this proved original equality, not an independent
closure embedding or an assumption that arbitrary source curves are identical.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionClosure

open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyCoreFunctionLocalization
open LocalSourceAssemblyCoreClosureLocalization

private def curveClosureEquiv {k : Type u} [Field k]
    {E E' : WeierstrassCurve k} (h : E = E') : Genuine.Ω E ≃ₐ[k] Genuine.Ω E' := by
  subst E'
  exact AlgEquiv.refl

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27

/-- The actual source cover, not a canonical-model substitution, supplies the
equality of elliptic curves underlying these original generic closures. -/
theorem originalCurve_eq : (localCurve h27 D w).E = (originalLocalCore D w).E :=
  congrArg (fun E : WeierstrassCurve D.Kt =>
    E.map (FinitePlace.embedding (D.V.sectFin w).maximalIdeal)) D.orb.XKu_to_XK.E_eq

/-- Equality transport into the SAME original source function closure. -/
def originalClosureEquiv : NativeFunctionClosure D w ≃ₐ[Iut.localCompletion (D.V.sectFin w)]
    FunctionClosure h27 D w :=
  curveClosureEquiv (originalCurve_eq h27 D w).symm

/-- The whole original function-field map now has the literal source codomain. -/
def sourceFunctionValue : CoreFunctions h27 D S →+* FunctionClosure h27 D w :=
  (originalClosureEquiv h27 D w).toRingHom.comp (functionValue h27 D S w)

/-- Its extension is the SAME previous whole closure map, transported once. -/
def sourceClosureValue : Closure h27 D S →+* FunctionClosure h27 D w :=
  (originalClosureEquiv h27 D w).toRingHom.comp
    (LocalSourceAssemblyCoreClosureLocalization.closureValue h27 D S w)

theorem sourceClosureValue_base (f : CoreFunctions h27 D S) :
    sourceClosureValue h27 D S w
      (algebraMap (CoreFunctions h27 D S) (Closure h27 D S) f) =
        sourceFunctionValue h27 D S w f := by
  change originalClosureEquiv h27 D w
    (LocalSourceAssemblyCoreClosureLocalization.closureValue h27 D S w _) = _
  rw [closureValue_base]
  rfl

/-- The original native completion inclusion is retained, with no scalar
renormalization or separate source constant map. -/
theorem sourceClosureValue_constants (a : WholeField D) :
    sourceClosureValue h27 D S w
      (algebraMap (WholeField D) (Closure h27 D S) a) =
        functionFieldBase h27 D w (finiteValue D w a) := by
  change originalClosureEquiv h27 D w
    (LocalSourceAssemblyCoreClosureLocalization.closureValue h27 D S w _) = _
  rw [closureValue_constants]
  exact (originalClosureEquiv h27 D w).commutes (finiteValue D w a)

/-- Every original marked algebraic-function root keeps its equation on the
literal source function closure, jointly under the one already chosen map. -/
theorem sourceClosureValue_root (n : ℕ) (a : Closure h27 D S)
    (f : CoreFunctions h27 D S)
    (ha : a ^ n = algebraMap (CoreFunctions h27 D S) (Closure h27 D S) f) :
    sourceClosureValue h27 D S w a ^ n = sourceFunctionValue h27 D S w f := by
  rw [← map_pow, ha, sourceClosureValue_base]

end Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionClosure

#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionClosure.originalCurve_eq
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionClosure.sourceClosureValue_base
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionClosure.sourceClosureValue_constants
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionClosure.sourceClosureValue_root
