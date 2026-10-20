import SourceThetaDataCarrier
import ActualOriginalThetaMarkedPathWitness
import ActualOriginalThetaAffineSchemePath
import Mathlib.Algebra.Field.ULift

#eval IO.println "marked-path existence: imports ready"

/-!
# Actual original relative path from connected geometric base change

The original residue S and source arithmetic A are fixed first.  The only
additional geometric condition is connectedness of the literal Spec(R tensor_K
Omega_p).  The ordinary scheme path is constructed by the proved Galois-category
theorem, then restricted to the actual original ALL-cover category; constant
sections derive its relative pointing. No path/pointing/action square is an input.

This is an application module, not a claim that the original normalization S,
arithmetic exact-sequence A or original geometric connectedness were constructed
merely by writing their types. Those are separate earlier source obligations.
SOURCE DRAFT until its genuine affine-scheme dependency and this consumer export.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaMarkedPathExistence
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverPath ActualOriginalThetaMarkedPathWitness

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (A : ConstantRestrictionData h27 D w)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)

/-- The SAME actual evaluation field, canonically lifted only to the scheme universe. -/
abbrev EvaluationField := ULift.{u} (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))

/-- Canonical field lift of the SAME original geometric scalar map. -/
def evaluationFieldEquiv :
    letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) ≃ₐ[GeometricRing h27 D w]
      EvaluationField h27 D w := by
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  exact { ULift.ringEquiv.symm with commutes' := fun _ => rfl }

/-- The actual finite-etale fiber is identified through this canonical field
equivalence, retaining every algebra and cover arrow. -/
def liftedEvaluationFibreIso :
    geometricEvaluationFibre h27 D w htwo hw z j S ≅
      (letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
       CommAlgCat.FiniteEtale.fiber.{u} (GeometricRing h27 D w)
         (EvaluationField h27 D w) ⋙ FintypeCat.incl) := by
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  exact NatIso.ofComponents (fun B =>
    (show (B.unop →ₐ[GeometricRing h27 D w]
        PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) ≃
      (B.unop →ₐ[GeometricRing h27 D w] EvaluationField h27 D w) from
      { toFun := fun f => (evaluationFieldEquiv h27 D w htwo hw z j S).toAlgHom.comp f
        invFun := fun f => (evaluationFieldEquiv h27 D w htwo hw z j S).symm.toAlgHom.comp f
        left_inv := fun f => by ext b; rfl
        right_inv := fun f => by ext b; rfl }).toIso) (by
      intro B C f
      ext b
      rfl)

/-- Actual scheme path existence on the literal original geometric base.
Connectedness is an explicit earlier geometric condition, not inferred from R
being a domain and not replaced by a path/marking oracle. -/
theorem nonempty_geometricPath
    [ConnectedSpace (AlgebraicGeometry.Spec (.of (GeometricRing h27 D w)))] :
    Nonempty (geometricEvaluationFibre h27 D w htwo hw z j S ≅
      geometricGenericFibre h27 D w A) := by
  letI := geometricEvaluationAlgebra h27 D w htwo hw z j S
  letI := geometricGenericAlgebra h27 D w A
  letI : IsAlgClosed (EvaluationField h27 D w) := {
    splits := fun p => by
      let down : EvaluationField h27 D w →+*
          PadicAlgCl (ActualNonarchPrimeStrip.prime D w) := ULift.ringEquiv.toRingHom
      let up : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+*
          EvaluationField h27 D w := ULift.ringEquiv.symm.toRingHom
      have h := (IsAlgClosed.splits (p.map down)).map up
      have hp : (p.map down).map up = p := by
        rw [Polynomial.map_map]
        have hcomp : up.comp down = RingHom.id (EvaluationField h27 D w) := by
          ext a
          rfl
        rw [hcomp,Polynomial.map_id]
      exact hp ▸ h }
  letI : IsAlgClosed (nativeAffine h27 D w).Ω :=
    IsAlgClosed.of_ringEquiv (FunctionClosure h27 D w) (nativeAffine h27 D w).Ω
      (nativeOmegaEquiv h27 D w).symm.toRingEquiv
  obtain ⟨beta⟩ := ActualOriginalThetaAffineSchemePath.nonempty_typeFiberIso
    (GeometricRing h27 D w) (EvaluationField h27 D w) (nativeAffine h27 D w).Ω
  exact ⟨liftedEvaluationFibreIso h27 D w htwo hw z j S ≪≫ beta⟩

/-- Construct an actual original ALL-cover path with the fixed source constants;
the relative marking is a conclusion of actual constant-section naturality. -/
theorem exists_pointed_path
    [ConnectedSpace (AlgebraicGeometry.Spec (.of (GeometricRing h27 D w)))] :
    ∃ gamma : GeometricPath h27 D w htwo hw z j S,
      IsNativeConstantPointed h27 D w htwo hw z j S gamma A := by
  obtain ⟨beta⟩ := nonempty_geometricPath h27 D w A htwo hw z j S
  exact ⟨restrictedPath h27 D w A htwo hw z j S beta,
    restrictedPath_pointed h27 D w A htwo hw z j S beta⟩

/-- The same constructed path also has the checked arithmetic section square. -/
theorem exists_pointed_arithmetic_path
    [ConnectedSpace (AlgebraicGeometry.Spec (.of (GeometricRing h27 D w)))] :
    ∃ gamma : GeometricPath h27 D w htwo hw z j S,
      IsNativeConstantPointed h27 D w htwo hw z j S gamma A ∧
      (A.etaleProjection h27 D w).comp
        (etaleDecomposition h27 D w htwo hw z j S gamma) = MonoidHom.id _ := by
  obtain ⟨gamma,hgamma⟩ := exists_pointed_path h27 D w A htwo hw z j S
  exact ⟨gamma,hgamma,
    ActualOriginalThetaConstantCoverApplication.arithmetic_section_square
      h27 D w htwo hw z j S gamma A hgamma⟩

end Iut.SourceFaithful.ActualOriginalThetaMarkedPathExistence
