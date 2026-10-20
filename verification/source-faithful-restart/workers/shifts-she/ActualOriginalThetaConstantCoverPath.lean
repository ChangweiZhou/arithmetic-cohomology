import SourceThetaDataCarrier
import ActualOriginalThetaConstantCoverFibres
import ActualThetaConstantRestrictionData

/-!
# Actual constant-cover transport along the SAME original marked geometric path

The action below is the EXISTING native GK action on true cover fibers,
transported along the same gamma. No arithmetic section square is assumed.
The actual path-dependent constant values are constructed and their transport
law is proved. A bare NatIso need not have the conventional constant marking.
The precise earlier pointed-path condition is exposed separately; existence
or satisfaction is NOT inferred merely from defining that condition.
-/
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaConstantCoverPath
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverFibres ActualLocalFieldRealization
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
local instance nativePadic : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w) :=
  Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out
local instance constantsAlgebra : Algebra (K h27 D w) (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom.toAlgebra

/-- Actual native GK action is K-linear for the SAME original completion embedding. -/
def galoisConstant (sigma : GK h27 D w) :
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) ≃ₐ[K h27 D w]
      PadicAlgCl (ActualNonarchPrimeStrip.prime D w) where
  __ := (galoisAction h27 D w sigma).toRingEquiv
  commutes' x := (galoisAction h27 D w sigma).commutes
    (completionImageEquiv (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) x)

/-- Native generic closure, not an independently chosen algebraic closure. -/
def nativeOmegaEquiv : (nativeAffine h27 D w).Ω ≃ₐ[K h27 D w] FunctionClosure h27 D w := by
  unfold nativeAffine
  rw [Orbicurve.temperedPresentation_of_charZero]
  exact AlgEquiv.refl

set_option maxHeartbeats 1000000 in
-- The original dependent quotient/closure equivalences have many elaboration paths.
/-- The existing native comparison is genuinely bijective in characteristic0.
Its actual Galois-action/constant formula is still a separate calculation. -/
theorem nativeComparison_bijective : Function.Bijective (nativeComparison h27 D w) := by
  change Function.Bijective (localCurve h27 D w).temperedPresentation.2.1
  rw [Orbicurve.temperedPresentation_of_charZero]
  exact ((Genuine.etaleEquiv (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (localCurve h27 D w).pm).trans
      (Genuine.pi1EquivC (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M (localCurve h27 D w).pm)).bijective

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)
/-- The SAME original point supplies the actual coordinate-ring algebra. -/
abbrev evaluationAlgebra : Algebra (nativeAffine h27 D w).R
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  (evaluationEmbedding h27 D w (point h27 D w htwo hw z j S)).toAlgebra

variable (F : Type u) [Field F] [Algebra (K h27 D w) F]
variable [FiniteDimensional (K h27 D w) F]
variable (e : F →ₐ[K h27 D w] PadicAlgCl (ActualNonarchPrimeStrip.prime D w))

/-- The true constant-cover fiber at the SAME original Tate/residue point. -/
def evaluationPoint : (fibre h27 D w htwo hw z j S).obj (constantCover h27 D w F) :=
by
  letI := evaluationAlgebra h27 D w htwo hw z j S
  letI : IsScalarTower (K h27 D w) (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (evaluationEmbedding_base h27 D w (point h27 D w htwo hw z j S) x).symm
  exact fibrePoint h27 D w F _ e

@[simp] theorem evaluationPoint_constant (b : F) :
    evaluationValue h27 D w (point h27 D w htwo hw z j S) (constantCover h27 D w F)
      (evaluationPoint h27 D w htwo hw z j S F e) (constantElement h27 D w F b) = e b :=
by
  letI := evaluationAlgebra h27 D w htwo hw z j S
  letI : IsScalarTower (K h27 D w) (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (evaluationEmbedding_base h27 D w (point h27 D w htwo hw z j S) x).symm
  change fibrePoint h27 D w F _ e (constantElement h27 D w F b) = e b
  exact fibrePoint_constant h27 D w F _ e b

/-- Derived from actual field postcomposition on this genuine constant cover. -/
theorem evaluationAction_point (sigma : GK h27 D w) :
    (evaluationAction h27 D w htwo hw z j S sigma).app (constantCover h27 D w F)
        (evaluationPoint h27 D w htwo hw z j S F e) =
      evaluationPoint h27 D w htwo hw z j S F ((galoisConstant h27 D w sigma).toAlgHom.comp e) := by
  letI := evaluationAlgebra h27 D w htwo hw z j S
  letI : IsScalarTower (K h27 D w) (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (evaluationEmbedding_base h27 D w (point h27 D w htwo hw z j S) x).symm
  apply fibre_ext h27 D w F
  intro b
  change galoisAction h27 D w sigma
    (evaluationValue h27 D w (point h27 D w htwo hw z j S) (constantCover h27 D w F)
      (evaluationPoint h27 D w htwo hw z j S F e) (constantElement h27 D w F b)) = _
  rw [evaluationPoint_constant]
  exact (evaluationPoint_constant h27 D w htwo hw z j S F
    ((galoisConstant h27 D w sigma).toAlgHom.comp e) b).symm

variable (gamma : GeometricPath h27 D w htwo hw z j S)

/-- Evaluation in the SAME actual native generic geometric fiber. -/
def genericValue (X : Covers h27 D w) (t : (genericFibre h27 D w).obj X) (b : X.B) :
    (nativeAffine h27 D w).Ω :=
  (show X.B →ₐ[(nativeAffine h27 D w).R] (nativeAffine h27 D w).Ω from t) b

/-- Actual point of the generic fiber produced by THIS same path. -/
def pathPoint : (genericFibre h27 D w).obj (constantCover h27 D w F) :=
  gamma.hom.app (constantCover h27 D w F) (evaluationPoint h27 D w htwo hw z j S F e)

/-- Actual path-dependent constant value, including any unmarked constant twist. -/
def pathConstantValue (b : F) : FunctionClosure h27 D w :=
  nativeOmegaEquiv h27 D w (genericValue h27 D w (constantCover h27 D w F)
    (pathPoint h27 D w htwo hw z j S F e gamma) (constantElement h27 D w F b))

/-- Exact transport on TRUE constant-cover fibers for ANY actual gamma.
It does not erase the constant twist or assume an arithmetic section. -/
theorem genericAction_pathPoint (sigma : GK h27 D w) :
    (genericAction h27 D w htwo hw z j S gamma sigma).app (constantCover h27 D w F)
        (pathPoint h27 D w htwo hw z j S F e gamma) =
      pathPoint h27 D w htwo hw z j S F ((galoisConstant h27 D w sigma).toAlgHom.comp e) gamma := by
  rw [genericAction_app]
  have hinv := congrArg
    (fun f : (fibre h27 D w htwo hw z j S).obj (constantCover h27 D w F) ⟶
      (fibre h27 D w htwo hw z j S).obj (constantCover h27 D w F) =>
        f (evaluationPoint h27 D w htwo hw z j S F e))
    (gamma.hom_inv_id_app (constantCover h27 D w F))
  change gamma.inv.app (constantCover h27 D w F)
    (pathPoint h27 D w htwo hw z j S F e gamma) =
      evaluationPoint h27 D w htwo hw z j S F e at hinv
  rw [hinv]
  change gamma.hom.app (constantCover h27 D w F)
    ((evaluationAction h27 D w htwo hw z j S sigma).app (constantCover h27 D w F)
      (evaluationPoint h27 D w htwo hw z j S F e)) = _
  rw [evaluationAction_point]
  rfl

/-- Actual transported constant values; the SAME original all-cover path is retained. -/
theorem genericAction_constant (sigma : GK h27 D w) (b : F) :
    nativeOmegaEquiv h27 D w
      (genericValue h27 D w (constantCover h27 D w F)
        ((genericAction h27 D w htwo hw z j S gamma sigma).app (constantCover h27 D w F)
          (pathPoint h27 D w htwo hw z j S F e gamma)) (constantElement h27 D w F b)) =
      pathConstantValue h27 D w htwo hw z j S F
        ((galoisConstant h27 D w sigma).toAlgHom.comp e) gamma b := by
  rw [genericAction_pathPoint]
  rfl

/-- The precise ordinary relative-basepoint marking on the TRUE finite constant
covers. This is the earlier pointed-path input over the FIXED native separable
closure, not an asserted witness, arithmetic square, theta identity or bound.
A bare GeometricPath does not include this condition. -/
def IsNativeConstantPointed (A : ConstantRestrictionData h27 D w) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra (K h27 D w) L]
    [FiniteDimensional (K h27 D w) L]
    (iota : L →ₐ[K h27 D w] PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) (b : L),
      pathConstantValue h27 D w htwo hw z j S L iota gamma b =
        A.constants h27 D w (iota b)

/-- Conditional ONLY on the exact earlier pointed-path marking above: actual
field action on every finite constant value is retained by this SAME path.
The marking itself is NOT constructed or declared automatic here. -/
theorem genericAction_marked_constant (A : ConstantRestrictionData h27 D w)
    (hm : IsNativeConstantPointed h27 D w htwo hw z j S gamma A)
    (sigma : GK h27 D w) (b : F) :
    nativeOmegaEquiv h27 D w
      (genericValue h27 D w (constantCover h27 D w F)
        ((genericAction h27 D w htwo hw z j S gamma sigma).app (constantCover h27 D w F)
          (pathPoint h27 D w htwo hw z j S F e gamma)) (constantElement h27 D w F b)) =
      A.constants h27 D w (galoisAction h27 D w sigma (e b)) := by
  rw [genericAction_constant]
  exact hm F ((galoisConstant h27 D w sigma).toAlgHom.comp e) b

/-- A genuine prequotient lift of the DERIVED decomposition, rather than an
independently chosen GK->Pi map. This is only a quotient representative. -/
def decompositionLift (sigma : GK h27 D w) : CurveGalois h27 D w :=
  (QuotientGroup.mk_surjective (etaleDecomposition h27 D w htwo hw z j S gamma sigma)).choose

theorem decompositionLift_eq (sigma : GK h27 D w) :
    curveQuotient h27 D w (decompositionLift h27 D w htwo hw z j S gamma sigma) =
      etaleDecomposition h27 D w htwo hw z j S gamma sigma :=
  (QuotientGroup.mk_surjective (etaleDecomposition h27 D w htwo hw z j S gamma sigma)).choose_spec

end Iut.SourceFaithful.ActualOriginalThetaConstantCoverPath
