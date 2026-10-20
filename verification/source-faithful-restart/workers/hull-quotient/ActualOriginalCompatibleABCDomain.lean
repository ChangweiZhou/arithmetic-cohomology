import ActualOriginalBadPlaceCompatibility
import Iut.Concrete.Main

/-!
# Restricted ABC consumer domain: the actual original scalar inclusion

Gate F DOMAIN repair only. IUT I Definition3.1(a),(e) uses the SAME inclusions
F_mod < F < K. The carried algebra of a generic InitialThetaData record is not
forced by its currently elaborated stored tower. Thus IsConcrete alone does
not identify the correct class. We retain exactly ScalarMapCompatibility in
the predicate accepted by the ALREADY predicate-parametric Corollary23 theorem.

This module alone is only the adapter. The matching existence proof must be
constructed from the actual thetaData choices, not assumed and renamed.
ActualOriginalCompatibleABCExistence/Tripod supply that proof in this pass.
No variant is proved; no literal3.12, source comparison, E1/E2 or ABC claim.
-/
noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualOriginalCompatibleABCDomain
open Iut NumberField
open ActualOriginalBadPlaceCompatibility
variable {T : Genl.HeightTheory}
variable {AG : AnabelianGeometry.{u}} {TG : TemperedGeometry AG}

/-- The concrete bundle AND the SAME original carried/canonical scalar map. -/
def IsCompatibleConcrete (X : Corollary312VariantData.{u,v} AG TG) : Prop :=
  ∃ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt)
    (TL : ThetaLocalData D LT) (QI : QPilotInputs D),
    ScalarMapCompatibility D ∧ X = concreteVariantData D LT TL QI

/-- The restriction strengthens the original predicate; IsConcrete alone
contains no carried/canonical compatibility witness. -/
theorem isConcrete_of_compatible {X : Corollary312VariantData.{u,v} AG TG}
    (h : IsCompatibleConcrete X) : IsConcrete X := by
  rcases h with ⟨D,LT,TL,QI,_,rfl⟩
  exact ⟨D,LT,TL,QI,rfl⟩

/-- Generic adapter on the RESTRICTED predicate. Its existence argument is
proved using actual constructors in the following modules, not introduced
as a new unverified headline premise. -/
theorem compatibleVariant_implies_abc (A : T.ProofPackage)
    (I : ∀ (K : T.CBS) (d : ℕ), Corollary22Inputs T K d)
    (ex : ∀ K d, ThetaDataExistence
      (IsCompatibleConcrete.{u,v} (AG := AG) (TG := TG)) (I K d))
    (cheb : ChebyshevBound) (pnt : PrimeCountingBound)
    (h312 : ∀ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt)
      (TL : ThetaLocalData D LT) (QI : QPilotInputs D), ScalarMapCompatibility D →
      Corollary312Variant (concreteVariantData.{u,v} D LT TL QI)) : ABC T :=
  cor312Variant_implies_abc A I ex cheb pnt
    (fun _ ⟨D,LT,TL,QI,hcompat,hX⟩ => hX ▸ h312 D LT TL QI hcompat)

end Iut.SourceFaithful.ActualOriginalCompatibleABCDomain

-- Fresh scoped named-declaration audit (pending compiler queue).
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCDomain.IsCompatibleConcrete
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCDomain.isConcrete_of_compatible
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCDomain.compatibleVariant_implies_abc
