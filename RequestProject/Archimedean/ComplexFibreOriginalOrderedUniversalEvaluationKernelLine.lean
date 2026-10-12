import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalQuotientComparison
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalBasePushforward
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceKernelPushforward
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalEvaluationBiproduct

/-!
# Original finite double-point evaluation KERNEL as the true base Cartier line

The first outstanding Cartier cocycle equation was
proved source-level in the preceding iteration, giving
unconditional product-ideal/insertion-kernel SHEAF isos.

The last genuine map problem is equality of the actual
product-ideal injection into I1 with the canonical
insertion-kernel injection. The corresponding exact rows,
under that ONE explicit equality, have isomorphic
supported quotient sheaves on the original total curve T.

THIS file transports that TRUE supported comparison to
the ACTUAL original ordered base B using only:

  * actual scheme morphism identity d=i≫pi,
  * pinned Scheme.Modules.pushforwardComp,
  * genuine section identity s2≫pi=id_B,
  * the existing exact categorical evaluation-kernel
    iso d_*I(j1)≅ker(ev_j1).

It thereby supplies the full relative receiving-line
comparison
   ker(ev_j1) ≅ s2^* I1,
and its reverse, *conditional only on the single true
original inclusion-map equality*. It does NOT assume
flatness or a rank-two bundle, nor does it claim that
the generally nonaffine pi_* preserves short exactness.

The line on the right is independently proven to be
locally rank one from original smoothness; therefore
the source establishes conditional locally rank one
of the genuine evaluation kernel.

Once inclusion coherence is discharged, the existing
unconditional split biproduct of d_*O_D gives the
rank-two locally free algebra sheaf. Establishing Flat d
and relative degree two from this genuine finite map
is the next independent mathematical producer.

Source-only, no Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Original genuine supported first incidence ideal
pushforward d_*I(j1) is canonically the true line
s2^*I1 on B when the sole ORIGINAL inclusion
coherence equality has been proved.

This transports an isomorphism of already finite-
supported sheaves and does not push an arbitrary
nonaffine-curve exact sequence. -/
noncomputable def originalUniversalFirstIncidenceIdealBaseLineIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalFirstKernelInclusionEquality C σ hSmooth) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ) ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (complexFibreOriginalOrderedFirstIdealModule C σ)) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let pi := complexFibreOriginalOrderedDoubleProjection C σ
  let F := complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ
  have h : i ≫ pi = complexFibreOriginalOrderedDoubleToParameters C σ := rfl
  exact
    ((Scheme.Modules.pushforwardCongr h).symm.app F) ≪≫
    (Scheme.Modules.pushforwardComp i pi).symm.app F ≪≫
    (Scheme.Modules.pushforward pi).mapIso
      (originalUniversalFirstSupportedQuotientIso C σ hSmooth hCoherence) ≪≫
    (complexFibreOriginalOrderedFirstThenSecond_quotientBaseIso C σ)

/-- The actual first-incidence EVALUATION KERNEL
is the ORIGINAL inverse-image Cartier line s2^*I1,
not a scalar free line selected independently.
The only outstanding premise is inclusion coherence. -/
noncomputable def originalUniversalFirstEvaluationKernelLineIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalFirstKernelInclusionEquality C σ hSmooth) :
    kernel (complexFibreOriginalOrderedFirstSplitEvaluation C σ) ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (complexFibreOriginalOrderedFirstIdealModule C σ)) :=
  (complexFibreOriginalOrderedFirstEvaluation_kernelIso C σ).symm ≪≫
    originalUniversalFirstIncidenceIdealBaseLineIso C σ hSmooth hCoherence

/-- The TRUE first original evaluation kernel is a
locally-rank-one line module ON B under the one actual
inclusion identity; no separate flatness hypothesis. -/
theorem originalUniversalFirstEvaluationKernel_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalFirstKernelInclusionEquality C σ hSmooth) :
    LocallyRankOne (kernel
      (complexFibreOriginalOrderedFirstSplitEvaluation C σ)) :=
  locallyRankOne_of_iso
    (originalUniversalFirstEvaluationKernelLineIso C σ hSmooth hCoherence)
    (complexFibreOriginalOrderedFirstIdeal_secondPullback_locallyRankOne
      C σ hSmooth)

/-- The original reverse incidence ideal on D pushed to
the true parameter B gives s1^*I2 under the second
inclusion equation, via the actual scheme identities. -/
noncomputable def originalUniversalSecondIncidenceIdealBaseLineIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalSecondKernelInclusionEquality C σ hSmooth) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ) ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        (complexFibreOriginalOrderedSecondIdealModule C σ)) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let pi := complexFibreOriginalOrderedDoubleProjection C σ
  let F := complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ
  have h : i ≫ pi = complexFibreOriginalOrderedDoubleToParameters C σ := rfl
  exact
    ((Scheme.Modules.pushforwardCongr h).symm.app F) ≪≫
    (Scheme.Modules.pushforwardComp i pi).symm.app F ≪≫
    (Scheme.Modules.pushforward pi).mapIso
      (originalUniversalSecondSupportedQuotientIso C σ hSmooth hCoherence) ≪≫
    (complexFibreOriginalOrderedSecondThenFirst_quotientBaseIso C σ)

/-- Genuine reverse kernel line on B, conditional only
on the real second inclusion-map equality. -/
noncomputable def originalUniversalSecondEvaluationKernelLineIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalSecondKernelInclusionEquality C σ hSmooth) :
    kernel (complexFibreOriginalOrderedSecondSplitEvaluation C σ) ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        (complexFibreOriginalOrderedSecondIdealModule C σ)) :=
  (complexFibreOriginalOrderedSecondEvaluation_kernelIso C σ).symm ≪≫
    originalUniversalSecondIncidenceIdealBaseLineIso C σ hSmooth hCoherence

/-- Locally rank one of the second genuine evaluation
kernel, derived from the original reverse Cartier line. -/
theorem originalUniversalSecondEvaluationKernel_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalSecondKernelInclusionEquality C σ hSmooth) :
    LocallyRankOne (kernel
      (complexFibreOriginalOrderedSecondSplitEvaluation C σ)) :=
  locallyRankOne_of_iso
    (originalUniversalSecondEvaluationKernelLineIso C σ hSmooth hCoherence)
    (complexFibreOriginalOrderedSecondIdeal_firstPullback_locallyRankOne
      C σ hSmooth)

end ArithCoh.Archimedean
