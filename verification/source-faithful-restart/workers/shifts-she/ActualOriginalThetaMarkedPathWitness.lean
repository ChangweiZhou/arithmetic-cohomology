import SourceThetaDataCarrier
import ActualOriginalThetaConstantCoverApplication
import Mathlib.RingTheory.Etale.Finite

#eval IO.println "marked-path: imports ready"

/-!
# Restrict an ordinary geometric path with the original constants fixed

The geometric category below is the ACTUAL ordinary finite-etale category of
`nativeAffine.R tensor_K PadicAlgCl`.  The original orbifold covers are sent to
their underlying algebras and base changed; no equivariant cover or arrow is
removed.  The native arithmetic embedding A.constants is fixed BEFORE choosing
the geometric path.  Naturality with actual constant-cover sections will force
the required relative constant pointing, rather than assuming that pointing.

Existence of the original normalization residue, the actual arithmetic exact
sequence and a path on this connected geometric scheme are separate earlier
geometric statements.  No such existence, theta class or comparison is asserted
merely by defining this construction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaMarkedPathWitness
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverFibres ActualOriginalThetaConstantCoverPath
open scoped TensorProduct

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
local instance nativePadic : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w) :=
  ActualOriginalThetaConstantCoverPath.nativePadic h27 D w
local instance constantsAlgebra : Algebra (K h27 D w)
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  ActualOriginalThetaConstantCoverPath.constantsAlgebra h27 D w

/-- Forget ONLY the equivariant structure, keeping every actual original cover
algebra and every actual cover map.  No equivalence of categories is claimed. -/
def underlyingCovers : Covers h27 D w ⥤
    (CommAlgCat.FiniteEtale.{u} (nativeAffine h27 D w).R)ᵒᵖ where
  obj X := by
    letI := X.finite
    letI := X.etale
    exact Opposite.op (CommAlgCat.FiniteEtale.of (nativeAffine h27 D w).R X.B)
  map {X Y} f := by
    letI := X.finite
    letI := X.etale
    letI := Y.finite
    letI := Y.etale
    exact (CommAlgCat.FiniteEtale.ofHom f.f).op

/-- The literal geometric base change over the FIXED original completion. -/
abbrev GeometricRing := (nativeAffine h27 D w).R ⊗[K h27 D w]
  PadicAlgCl (ActualNonarchPrimeStrip.prime D w)

/-- Original ALL-cover functor to the larger, ordinary geometric scheme category. -/
def geometricBaseChange : Covers h27 D w ⥤
    (CommAlgCat.FiniteEtale.{u} (GeometricRing h27 D w))ᵒᵖ :=
  underlyingCovers h27 D w ⋙
    (CommAlgCat.FiniteEtale.baseChange (nativeAffine h27 D w).R
      (GeometricRing h27 D w)).op

variable (A : ConstantRestrictionData h27 D w)

/-- SAME A.constants, expressed in the actual native generic geometric field. -/
def genericConstants : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →ₐ[K h27 D w]
    (nativeAffine h27 D w).Ω where
  toRingHom := (nativeOmegaEquiv h27 D w).symm.toRingHom.comp (A.constants h27 D w)
  commutes' x := by
    apply (nativeOmegaEquiv h27 D w).injective
    change nativeOmegaEquiv h27 D w ((nativeOmegaEquiv h27 D w).symm
        (A.constants h27 D w (algebraMap (K h27 D w) _ x))) =
      nativeOmegaEquiv h27 D w (algebraMap (K h27 D w) _ x)
    rw [AlgEquiv.apply_symm_apply,(nativeOmegaEquiv h27 D w).commutes]
    exact A.constants_base h27 D w x

/-- Fixed generic point of the actual geometric base change. -/
def genericGeometricMap : GeometricRing h27 D w →ₐ[K h27 D w]
    (nativeAffine h27 D w).Ω :=
  Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom (K h27 D w) (nativeAffine h27 D w).R (nativeAffine h27 D w).Ω)
    (genericConstants h27 D w A) (fun _ _ => Commute.all _ _)

abbrev geometricGenericAlgebra : Algebra (GeometricRing h27 D w)
    (nativeAffine h27 D w).Ω := (genericGeometricMap h27 D w A).toRingHom.toAlgebra

theorem geometricGenericTower :
    letI := geometricGenericAlgebra h27 D w A
    IsScalarTower (nativeAffine h27 D w).R
      (GeometricRing h27 D w) (nativeAffine h27 D w).Ω := by
  letI := geometricGenericAlgebra h27 D w A
  exact IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap (nativeAffine h27 D w).R _ r =
      genericGeometricMap h27 D w A (r ⊗ₜ[K h27 D w] 1)
    simp [genericGeometricMap]

/-- Generic geometric fiber, on ordinary finite-etale algebras of the actual base change. -/
def geometricGenericFibre :
    (CommAlgCat.FiniteEtale.{u} (GeometricRing h27 D w))ᵒᵖ ⥤ Type u := by
  letI := geometricGenericAlgebra h27 D w A
  exact CommAlgCat.FiniteEtale.fiber (GeometricRing h27 D w) (nativeAffine h27 D w).Ω ⋙
    FintypeCat.incl

#eval IO.println "marked-path: fixed generic endpoint defined"

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)

abbrev evaluationRAlgebra : Algebra (nativeAffine h27 D w).R
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  evaluationAlgebra h27 D w htwo hw z j S
theorem evaluationKTower :
    letI := evaluationRAlgebra h27 D w htwo hw z j S
    IsScalarTower (K h27 D w) (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) := by
  letI := evaluationRAlgebra h27 D w htwo hw z j S
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (evaluationEmbedding_base h27 D w (point h27 D w htwo hw z j S) x).symm

/-- Original residue point, after the SAME fixed geometric base change. -/
def evaluationGeometricMap : GeometricRing h27 D w →ₐ[K h27 D w]
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) := by
  letI := evaluationRAlgebra h27 D w htwo hw z j S
  letI := evaluationKTower h27 D w htwo hw z j S
  exact Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom (K h27 D w) (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)))
    (AlgHom.id _ _) (fun _ _ => Commute.all _ _)

abbrev geometricEvaluationAlgebra : Algebra (GeometricRing h27 D w)
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  (evaluationGeometricMap h27 D w htwo hw z j S).toRingHom.toAlgebra
theorem geometricEvaluationTower :
    letI := evaluationRAlgebra h27 D w htwo hw z j S
    letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
    IsScalarTower (nativeAffine h27 D w).R
      (GeometricRing h27 D w) (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) := by
  letI := evaluationRAlgebra h27 D w htwo hw z j S
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  exact IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap (nativeAffine h27 D w).R _ r =
      evaluationGeometricMap h27 D w htwo hw z j S (r ⊗ₜ[K h27 D w] 1)
    simp [evaluationGeometricMap]

/-- Geometric fiber of the SAME original residue on ordinary basechanged covers. -/
def geometricEvaluationFibre :
    (CommAlgCat.FiniteEtale.{u} (GeometricRing h27 D w))ᵒᵖ ⥤ Type u := by
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  exact CommAlgCat.FiniteEtale.fiber (GeometricRing h27 D w)
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) ⋙ FintypeCat.incl

#eval IO.println "marked-path: original residue endpoint defined"

/-- Actual basechange-fiber identification at the original residue point. -/
def evaluationRestriction : fibre h27 D w htwo hw z j S ≅
    geometricBaseChange h27 D w ⋙ geometricEvaluationFibre h27 D w htwo hw z j S := by
  letI := evaluationRAlgebra h27 D w htwo hw z j S
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  letI := geometricEvaluationTower h27 D w htwo hw z j S
  exact NatIso.ofComponents (fun X =>
    (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) X.B
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))).toIso) (by
    intro X Y f
    ext t
    change (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) Y.B (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)))
        ((show X.B →ₐ[(nativeAffine h27 D w).R]
          PadicAlgCl (ActualNonarchPrimeStrip.prime D w) from t).comp f.f) =
      ((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
        (GeometricRing h27 D w) X.B (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))) t).comp
          (Algebra.TensorProduct.map (AlgHom.id (GeometricRing h27 D w) _) f.f)
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext b
      simp [Algebra.TensorProduct.liftEquivRight])

/-- Actual basechange-fiber identification at the FIXED native generic point. -/
def genericRestriction : genericFibre h27 D w ≅
    geometricBaseChange h27 D w ⋙ geometricGenericFibre h27 D w A := by
  letI := geometricGenericAlgebra h27 D w A
  letI := geometricGenericTower h27 D w A
  exact NatIso.ofComponents (fun X =>
    (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) X.B (nativeAffine h27 D w).Ω).toIso) (by
    intro X Y f
    ext t
    change (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) Y.B (nativeAffine h27 D w).Ω)
        ((show X.B →ₐ[(nativeAffine h27 D w).R] (nativeAffine h27 D w).Ω from t).comp f.f) =
      ((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
        (GeometricRing h27 D w) X.B (nativeAffine h27 D w).Ω) t).comp
          (Algebra.TensorProduct.map (AlgHom.id (GeometricRing h27 D w) _) f.f)
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext b
      simp [Algebra.TensorProduct.liftEquivRight])

/-- Restrict an actual ordinary-scheme geometric path to ALL original equivariant covers.
A.constants and both geometric endpoint maps are fixed before this path is selected. -/
def restrictedPath
    (beta : geometricEvaluationFibre h27 D w htwo hw z j S ≅
      geometricGenericFibre h27 D w A) : GeometricPath h27 D w htwo hw z j S :=
  evaluationRestriction h27 D w htwo hw z j S ≪≫
    Functor.isoWhiskerLeft (geometricBaseChange h27 D w) beta ≪≫
      (genericRestriction h27 D w A).symm

#eval IO.println "marked-path: literal ALL-cover path restriction defined"

/-- Unit cover of the ACTUAL geometric affine scheme. -/
def geometricUnit : (CommAlgCat.FiniteEtale.{u} (GeometricRing h27 D w))ᵒᵖ :=
  Opposite.op (CommAlgCat.FiniteEtale.of (GeometricRing h27 D w) (GeometricRing h27 D w))

variable (F : Type u) [Field F] [Algebra (K h27 D w) F]
variable [FiniteDimensional (K h27 D w) F]
variable (iota : F →ₐ[K h27 D w] PadicAlgCl (ActualNonarchPrimeStrip.prime D w))

/-- Genuine constant specialization into the geometric base ring: r tensor b
goes to r tensor iota(b), using the SAME original constant-cover presentation. -/
def constantSpecialization : (constantCover h27 D w F).B →ₐ[(nativeAffine h27 D w).R]
    GeometricRing h27 D w :=
  (Algebra.TensorProduct.map (AlgHom.id (nativeAffine h27 D w).R _) iota).comp
    (presentation h27 D w F).toAlgHom

theorem constantSpecialization_value (b : F) :
    constantSpecialization h27 D w F iota (constantElement h27 D w F b) =
      (1 : (nativeAffine h27 D w).R) ⊗ₜ[K h27 D w] iota b := by
  simp [constantSpecialization,constantElement]

/-- An ACTUAL section of each geometric constant cover for each finite
constant embedding.  It is constructed before any path or pointing condition. -/
def geometricConstantSection : geometricUnit h27 D w ⟶
    (geometricBaseChange h27 D w).obj (constantCover h27 D w F) :=
  (CommAlgCat.FiniteEtale.ofHom
    ((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) (constantCover h27 D w F).B (GeometricRing h27 D w))
      (constantSpecialization h27 D w F iota))).op

def evaluationUnitPoint : (geometricEvaluationFibre h27 D w htwo hw z j S).obj
    (geometricUnit h27 D w) := by
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  exact Algebra.ofId _ _

def genericUnitPoint : (geometricGenericFibre h27 D w A).obj (geometricUnit h27 D w) := by
  letI := geometricGenericAlgebra h27 D w A
  exact Algebra.ofId _ _

/-- The section selects the SAME original finite constant embedding at the
residue endpoint; this is tensor evaluation, not a path-marking hypothesis. -/
theorem evaluationRestriction_constant_section :
    (evaluationRestriction h27 D w htwo hw z j S).hom.app (constantCover h27 D w F)
        (ActualOriginalThetaConstantCoverPath.evaluationPoint h27 D w htwo hw z j S F iota) =
      (geometricEvaluationFibre h27 D w htwo hw z j S).map
        (geometricConstantSection h27 D w F iota)
        (evaluationUnitPoint h27 D w htwo hw z j S) := by
  letI := evaluationRAlgebra h27 D w htwo hw z j S
  letI := evaluationKTower h27 D w htwo hw z j S
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  letI := geometricEvaluationTower h27 D w htwo hw z j S
  apply (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
    (GeometricRing h27 D w) (constantCover h27 D w F).B
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))).symm.injective
  change (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) (constantCover h27 D w F).B
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))).symm
      ((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
        (GeometricRing h27 D w) (constantCover h27 D w F).B
        (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)))
        (ActualOriginalThetaConstantCoverPath.evaluationPoint h27 D w htwo hw z j S F iota)) =
    (Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) (constantCover h27 D w F).B
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))).symm
      ((Algebra.ofId (GeometricRing h27 D w) _).comp
        ((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
          (GeometricRing h27 D w) (constantCover h27 D w F).B (GeometricRing h27 D w))
          (constantSpecialization h27 D w F iota)))
  rw [Equiv.symm_apply_apply]
  apply fibre_ext h27 D w F
  intro b
  have he : (show (constantCover h27 D w F).B →ₐ[(nativeAffine h27 D w).R]
      PadicAlgCl (ActualNonarchPrimeStrip.prime D w) from
        ActualOriginalThetaConstantCoverPath.evaluationPoint h27 D w htwo hw z j S F iota)
      (constantElement h27 D w F b) = iota b :=
    evaluationPoint_constant h27 D w htwo hw z j S F iota b
  simp [Algebra.TensorProduct.liftEquivRight,constantSpecialization_value,he]
  change iota b = evaluationGeometricMap h27 D w htwo hw z j S
    (1 ⊗ₜ[K h27 D w] iota b)
  simp [evaluationGeometricMap]

/-- The identical actual section selects A.constants(iota(b)) at the fixed
generic endpoint.  A was fixed before the geometric path was selected. -/
theorem genericRestriction_constant_section_value (b : F) :
    nativeOmegaEquiv h27 D w
      (genericValue h27 D w (constantCover h27 D w F)
        ((genericRestriction h27 D w A).inv.app (constantCover h27 D w F)
          ((geometricGenericFibre h27 D w A).map
            (geometricConstantSection h27 D w F iota) (genericUnitPoint h27 D w A)))
        (constantElement h27 D w F b)) = A.constants h27 D w (iota b) := by
  letI := geometricGenericAlgebra h27 D w A
  letI := geometricGenericTower h27 D w A
  change nativeOmegaEquiv h27 D w
    (((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
      (GeometricRing h27 D w) (constantCover h27 D w F).B (nativeAffine h27 D w).Ω).symm
        ((Algebra.ofId (GeometricRing h27 D w) _).comp
          ((Algebra.TensorProduct.liftEquivRight (nativeAffine h27 D w).R
            (GeometricRing h27 D w) (constantCover h27 D w F).B (GeometricRing h27 D w))
            (constantSpecialization h27 D w F iota))))
      (constantElement h27 D w F b)) = _
  simp [Algebra.TensorProduct.liftEquivRight,constantSpecialization_value]
  change nativeOmegaEquiv h27 D w
    (genericGeometricMap h27 D w A (1 ⊗ₜ[K h27 D w] iota b)) = _
  simp [genericGeometricMap,genericConstants]

#eval IO.println "marked-path: actual finite-constant sections checked"

/-- Naturality with those ACTUAL constant sections forces the original
relative pointing. No constant-action identity or arithmetic square is assumed. -/
theorem restrictedPath_pointed
    (beta : geometricEvaluationFibre h27 D w htwo hw z j S ≅
      geometricGenericFibre h27 D w A) :
    IsNativeConstantPointed h27 D w htwo hw z j S
      (restrictedPath h27 D w A htwo hw z j S beta) A := by
  intro F _ _ _ iota b
  have hn := congrArg
    (fun f : (geometricEvaluationFibre h27 D w htwo hw z j S).obj (geometricUnit h27 D w) ⟶
        (geometricGenericFibre h27 D w A).obj
          ((geometricBaseChange h27 D w).obj (constantCover h27 D w F)) =>
      f (evaluationUnitPoint h27 D w htwo hw z j S))
    (beta.hom.naturality (geometricConstantSection h27 D w F iota))
  change beta.hom.app ((geometricBaseChange h27 D w).obj (constantCover h27 D w F))
      ((geometricEvaluationFibre h27 D w htwo hw z j S).map
        (geometricConstantSection h27 D w F iota) (evaluationUnitPoint h27 D w htwo hw z j S)) =
    (geometricGenericFibre h27 D w A).map (geometricConstantSection h27 D w F iota)
      (beta.hom.app (geometricUnit h27 D w) (evaluationUnitPoint h27 D w htwo hw z j S)) at hn
  have hu : beta.hom.app (geometricUnit h27 D w)
      (evaluationUnitPoint h27 D w htwo hw z j S) = genericUnitPoint h27 D w A := by
    letI := geometricGenericAlgebra h27 D w A
    change (show GeometricRing h27 D w →ₐ[GeometricRing h27 D w]
      (nativeAffine h27 D w).Ω from beta.hom.app (geometricUnit h27 D w)
        (evaluationUnitPoint h27 D w htwo hw z j S)) =
      (show GeometricRing h27 D w →ₐ[GeometricRing h27 D w]
        (nativeAffine h27 D w).Ω from genericUnitPoint h27 D w A)
    exact Subsingleton.elim _ _
  rw [hu,← evaluationRestriction_constant_section h27 D w htwo hw z j S F iota] at hn
  change nativeOmegaEquiv h27 D w
    (genericValue h27 D w (constantCover h27 D w F)
      ((genericRestriction h27 D w A).inv.app (constantCover h27 D w F)
        (beta.hom.app ((geometricBaseChange h27 D w).obj (constantCover h27 D w F))
          ((evaluationRestriction h27 D w htwo hw z j S).hom.app (constantCover h27 D w F)
            (ActualOriginalThetaConstantCoverPath.evaluationPoint h27 D w htwo hw z j S F iota))))
      (constantElement h27 D w F b)) = _
  rw [hn]
  exact genericRestriction_constant_section_value h27 D w A F iota b

#check @restrictedPath_pointed

end Iut.SourceFaithful.ActualOriginalThetaMarkedPathWitness
