import FormalSchemes.TateOverlapImmersion
noncomputable section
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACompletionTransport
theorem awayCompletionHom_congr {A : Type u} [CommRing A]
    (J : Ideal A) (f : A) {K : Ideal (Localization.Away f)}
    (h : J.map (algebraMap A (Localization.Away f)) = K) (a : A) :
    AdicCompletion.congrIdeal h (awayCompletionHom J f a) =
      algebraMap A (AdicCompletion K (Localization.Away f)) a := by
  subst K
  rfl

end Iut.SourceFaithful.GateACompletionTransport
#print axioms Iut.SourceFaithful.GateACompletionTransport.awayCompletionHom_congr
