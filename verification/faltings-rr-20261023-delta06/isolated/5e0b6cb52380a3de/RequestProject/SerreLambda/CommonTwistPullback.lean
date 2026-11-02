module

public import RequestProject.TwistGeneration.FiniteTwistResolution
public import RequestProject.ClosedImmersion.GlobalCoherence
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! The finite-presentation adapter needed to construct a common strict
twist-resolution for one original source morphism. Actual biproducts and
pullbacks are treated by affine module presentations and the actual kernel
comparison; no resolution-comparison or trace square is assumed. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.TwistGeneration ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation]

/-- A genuine finite presentation of the actual binary sum on each affine
open, built from its two original finite section modules. -/
def commonTwistBiprodAffinePresentation (U : X.Opens) (hU : IsAffineOpen U) :
    {P : SheafOfModules.Presentation ((M ⊞ N).over U) // P.IsFinite} := by
  let S := Γ(X, U)
  haveI : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI := restrict_isFinitePresentation M hU.fromSpec
  haveI := restrict_isFinitePresentation N hU.fromSpec
  let A := (moduleSpecΓFunctor (R := S)).obj (M.restrict hU.fromSpec)
  let B := (moduleSpecΓFunctor (R := S)).obj (N.restrict hU.fromSpec)
  haveI : Module.Finite S A := finite_sections_of_isFinitePresentation (M.restrict hU.fromSpec)
  haveI : Module.Finite S B := finite_sections_of_isFinitePresentation (N.restrict hU.fromSpec)
  haveI : Module.Finite S (A ⊞ B : ModuleCat S) :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd A B).symm.toLinearEquiv
  haveI : Module.FinitePresentation S (A ⊞ B : ModuleCat S) := Module.finitePresentation_of_finite S _
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (M.restrict hU.fromSpec)
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (N.restrict hU.fromSpec)
  haveI : PreservesBinaryBiproducts (tilde.functor S) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tilde.functor S)
  haveI : PreservesBinaryBiproducts (Scheme.Modules.restrictFunctor hU.fromSpec) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (Scheme.Modules.restrictFunctor hU.fromSpec)
  let e : tilde (A ⊞ B) ≅ (M ⊞ N).restrict hU.fromSpec :=
    (tilde.functor S).mapBiprod A B ≪≫
      biprod.mapIso (asIso (M.restrict hU.fromSpec).fromTildeΓ)
        (asIso (N.restrict hU.fromSpec).fromTildeΓ) ≪≫
      ((Scheme.Modules.restrictFunctor hU.fromSpec).mapBiprod M N).symm
  let P := finiteTildePresentation (A ⊞ B)
  haveI : P.val.IsFinite := P.property
  exact ⟨presentationOverOfAffineRestriction (M ⊞ N) U hU
    (P.val.of_isIso e.hom), inferInstance⟩

/-- Actual finitely presented sheaves are closed under the binary sum used
in the common-resolution pullback. -/
theorem commonTwistBiprod_isFinitePresentation : (M ⊞ N).IsFinitePresentation := by
  let D : SheafOfModules.QuasicoherentData (M ⊞ N) :=
    { I := X.affineOpens
      X := fun U => U.1
      coversTop := (Opens.coversTop_iff _).mpr (iSup_affineOpens_eq_top X)
      presentation U := (commonTwistBiprodAffinePresentation M N U.1 U.2).val }
  haveI : D.IsFinitePresentation :=
    { isFinite_presentation U := (commonTwistBiprodAffinePresentation M N U.1 U.2).property }
  constructor
  exact ⟨D, inferInstance⟩

/-- The actual pullback of two finite source sheaves over a quasicoherent
target is finitely presented. Its object is identified with the actual
kernel of the difference map on the actual binary sum. -/
theorem commonTwistPullback_isFinitePresentation {T : X.Modules} [T.IsQuasicoherent]
    (f : M ⟶ T) (g : N ⟶ T) : (pullback f g).IsFinitePresentation := by
  haveI := commonTwistBiprod_isFinitePresentation M N
  haveI := kernel_isFinitePresentation (biprod.desc f (-g))
  let e : pullback f g ≅ kernel (biprod.desc f (-g)) :=
    (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct f g).conePointUniqueUpToIso
      (limit.isLimit (parallelPair (biprod.desc f (-g)) 0))
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm inferInstance

end ArithCoh.SerreLambda
